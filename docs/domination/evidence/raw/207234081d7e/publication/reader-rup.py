"""Solver-free RUP reader for frozen finite lower-bound certificates.
The five routines below are extracted from the project's previously replayed
LeafPortProof.py, without solver generation or Optima infrastructure.
Run python reader-rup.py --manifest to reconstruct formulas and hashes.
Run python reader-rup.py to replay all three refutations (may take minutes).
Only Python standard library is needed; do not run with -O.
"""
from itertools import combinations, product
import base64, hashlib, json, zlib, argparse
from collections import defaultdict
from pathlib import Path
OFF=[(a,b) for a,b in product(range(3),repeat=2) if (a,b)!=(1,1)]
def geometry(H):
    V=sorted((3*x+a,3*y+b) for x,y in H for a,b in OFF)
    S=set(V)
    N={p:{(p[0]+dx,p[1]+dy) for dx,dy in ((0,0),(0,1),(0,-1),(1,0),(-1,0))}&S for p in V}
    P={p for p in V if (p[0]%3==1)!=(p[1]%3==1)}
    assert len(P)==4*len(H) and all(1<=len(N[q]&P)<=2 for q in V)
    return V,N,P

def counter(terms,limit,top):
    """Forward threshold implications: c[i,j] means >=j of first i.
    We prohibit c[i,limit+1]; the true threshold assignment witnesses
    extension whenever the input count is <=limit."""
    out=[]; prev={}
    for i,x in enumerate(terms,1):
        cur={}
        for j in range(1,min(i,limit+1)+1):
            top+=1;cur[j]=top
            if j==1:out.append([-x,cur[j]])
            if j in prev:out.append([-prev[j],cur[j]])
            if j>1 and j-1 in prev:out.append([-x,-prev[j-1],cur[j]])
        if limit+1 in cur:out.append([-cur[limit+1]])
        prev=cur
    return out,top

def formula(H,d,ind=False,relaxed=()):
    V,N,P=geometry(H);idx={p:i+1 for i,p in enumerate(V)}
    R=set(relaxed);assert R<=set(V)
    C=[sorted(idx[q] for q in N[p]) for p in V if p not in R]
    if ind:C.extend([-idx[p],-idx[q]] for p in V for q in sorted(N[p]) if p<q)
    top=len(V);terms=[idx[q] for q in V if len(N[q]&P)==1]
    for p in sorted(P):
        hits=sorted(idx[q] for q in N[p])
        for k in range(1 if p in R else 2,len(hits)+1):
            top+=1;terms.append(top)
            C.extend([-q for q in s]+[top] for s in combinations(hits,k))
    # Relaxed ports need zero rather than one cover incidence. Thus
    # 2|D| = 4|H|-|P intersect R| + defect + surplus.
    tail,top=counter(terms,2*d+len(P&R),top)
    return V,N,P,C+tail,top

def dimacs(C,n):
    return ("p cnf %d %d\n"%(n,len(C))+"".join(" ".join(map(str,c))+" 0\n" for c in C)).encode("ascii")

class Rup:
    """Independent watched-literal unit propagation. No SAT library.
    Deletions are ignored, which only strengthens the premise of each RUP
    implication. A proof containing any non-RUP addition is rejected."""
    def __init__(self,C,n):
        self.n=n;self.C=[];self.watch=defaultdict(list);self.units=[];self.empty=False
        for c in C:self.add(c)
    def add(self,c):
        c=list(dict.fromkeys(c))
        if not c:self.empty=True;return
        assert all(0<abs(x)<=self.n for x in c)
        if any(-x in c for x in c):return
        if len(c)==1:self.units.append(c[0]);return
        i=len(self.C);self.C.append(c);self.watch[c[0]].append(i);self.watch[c[1]].append(i)
    def contradiction(self,assumptions):
        if self.empty:return True
        val=[0]*(self.n+1);trail=[]
        def get(x):return val[abs(x)] if x>0 else -val[abs(x)]
        def put(x):
            v=get(x)
            if v==-1:return False
            if not v:val[abs(x)]=1 if x>0 else -1;trail.append(x)
            return True
        for x in self.units:
            if not put(x):return True
        for x in assumptions:
            if not put(x):return True
        pos=0
        while pos<len(trail):
            false=-trail[pos];pos+=1
            w=self.watch[false];i=0
            while i<len(w):
                c=self.C[w[i]]
                if c[0]==false:c[0],c[1]=c[1],c[0]
                assert c[1]==false
                other=c[0]
                if get(other)==1:i+=1;continue
                k=next((k for k in range(2,len(c)) if get(c[k])!=-1),None)
                if k is not None:
                    c[1],c[k]=c[k],c[1]
                    self.watch[c[1]].append(w[i]);w[i]=w[-1];w.pop()
                    continue
                if not put(other):return True
                i+=1
        return False
    def verify(self,proof):
        count=0;ended=False
        for line in proof.splitlines():
            f=line.split()
            if not f or f[0] in ("c","d"):continue
            if f[-1]!="0":raise ValueError("bad proof terminator")
            c=[int(x) for x in f[:-1]]
            if not all(0<abs(x)<=self.n for x in c):raise ValueError("proof variable out of range")
            if not self.contradiction([-x for x in c]):raise ValueError("non-RUP addition %d"%count)
            self.add(c);count+=1
            if not c:ended=True;break
        if not ended:raise ValueError("no derived empty clause")
        return count

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest",action="store_true",help="verify exact formula and proof bytes; no RUP replay")
    parser.add_argument("--case",type=int,choices=(1,2,3))
    args=parser.parse_args()
    records=json.loads(Path(__file__).with_name("reader-rup-certificates.json").read_text(encoding="utf-8"))
    for i,r in enumerate(records,1):
        if args.case and args.case!=i:continue
        H=set(map(tuple,r["H"]))
        V,N,P,C,n=formula(H,r["d"],r["independent"],r["relaxed"] and tuple(map(tuple,r["relaxed"])) or ())
        cert=r["certificate"]
        actual=hashlib.sha256(dimacs(C,n)).hexdigest()
        assert actual==cert["cnf"],r["name"]
        proof=zlib.decompress(base64.b64decode(cert["proof"])).decode()
        h=hashlib.sha256(proof.encode()).hexdigest()
        if "proof_sha256" in cert:assert h==cert["proof_sha256"]
        if args.manifest:
            print("FORMULA_MATCH",i,len(V),n,len(C),h,flush=True)
            continue
        steps=Rup(C,n).verify(proof)
        if "steps" in cert:assert steps==cert["steps"]
        print("RUP_PASS",i,r["name"],steps,flush=True)
    if not args.manifest:
        try:Rup([[1]],2).verify("2 0\n0\n")
        except ValueError:pass
        else:raise AssertionError("false proof accepted")
        print("Selected refutations replayed successfully.",flush=True)
if __name__=="__main__":
    main()
