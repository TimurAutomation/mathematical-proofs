"""Exact min/count row transfer for the finite graphs in the two papers.
Python 3.10+, standard library only. Run: python reader-replay.py
The recurrence is exhaustive, not a heuristic. Large widths are expensive.
The default runs small-width finite checks, not the width-21 certificate.
"""
from functools import lru_cache

def vertices(mask):
    return {(3*a+x,3*b+y) for a,b in mask for x in range(3)
            for y in range(3) if (x,y)!=(1,1)}

def row_masks(mask):
    v=vertices(mask)
    return [sum(1<<x for x,y in v if y==r)
            for r in range(max(y for x,y in v)+1)] if v else []

@lru_cache(None)
def choices(occupied,independent):
    s=occupied
    out=[]
    while True:
        if not independent or not (s & (s<<1)):
            out.append((s,s.bit_count()))
        if s==0:
            return tuple(out)
        s=(s-1)&occupied

def step(table,occupied,next_occupied,independent):
    out={}
    for (prev,pending),(cost,count) in table.items():
        for s,k in choices(occupied,independent):
            if pending & ~s or (independent and prev&s):
                continue
            q=occupied & ~(prev|s|(s<<1)|(s>>1))
            if q & ~next_occupied:
                continue
            key=(s,q)
            c=cost+k
            old=out.get(key)
            if old is None or c<old[0]:
                out[key]=(c,count)
            elif c==old[0]:
                out[key]=(c,old[1]+count)
    return out

def terminal(table):
    feasible=[(c,n) for (s,q),(c,n) in table.items() if q==0]
    k=min(c for c,n in feasible)
    return k,sum(n for c,n in feasible if c==k)

def exact(mask,independent=False):
    rows=row_masks(mask)
    table={(0,0):(0,1)}
    for i,occ in enumerate(rows):
        table=step(table,occ,rows[i+1] if i+1<len(rows) else 0,independent)
    return terminal(table)

def strip(w,h,independent):
    full=(1<<(3*w))-1
    middle=full^sum(1<<i for i in range(1,3*w,3))
    table={(0,0):(0,1)}
    result={}
    for k in range(1,h+1):
        for occ,nxt in [(full,middle),(middle,full),(full,full)]:
            table=step(table,occ,nxt,independent)
        norm={s:(c-2*w*k,n) for s,(c,n) in table.items()}
        result[k]=(norm,terminal(norm))
    return result

def witness(mask,rows,independent):
    v=vertices(mask)
    d={(x,y) for y,m in enumerate(rows) for x in range(m.bit_length()) if m>>x&1}
    assert d<=v
    assert all(any(p in d for p in ((x,y),(x-1,y),(x+1,y),(x,y-1),(x,y+1))) for x,y in v)
    if independent:
        assert all((x+1,y) not in d and (x,y+1) not in d for x,y in d)
    return len(d)

FRAME_WITNESSES = [(False, [1198370, 8, 299601, 1048580, 0, 262145, 1050916, 0, 262729, 1067012, 0, 266753, 1065540, 2112, 270593, 1049604, 2048, 262657, 1048580, 262144, 524289, 149796, 1048576, 299593], 74), (True, [1198373, 0, 299593, 1048580, 0, 262145, 1050916, 0, 262729, 1067012, 4096, 270849, 1050948, 16384, 266817, 1050628, 0, 264705, 1048580, 0, 262145, 1198372, 0, 1348169], 75)]

def check_pump_words():
    full=(1<<12)-1
    middle=full^sum(1<<i for i in range(1,12,3))
    P=(585,2048,292,1097,256,2084,649,0,2404,777,32,2180,529,64,2316,801,0,2124)
    U=(801,0,2124)
    W=(777,32,2180,529,64,2316,801,0,2124)
    Q=(777,32,2180,529,68,2321)
    def follow(word,state,terminal_word=False):
        prev,pending=state
        cost=0
        for j,s in enumerate(word):
            occ=(full,middle,full)[j%3]
            nxt=0 if terminal_word and j+1==len(word) else (full,middle,full)[(j+1)%3]
            assert not (s&~occ) and not (pending&~s)
            pending=occ&~(prev|s|(s<<1)|(s>>1))
            assert not (pending&~nxt)
            prev=s
            cost+=s.bit_count()
        return (prev,pending),cost
    state=(2124,769)
    assert follow(P,(0,0))==(state,49)
    assert follow(U,state)==(state,8)
    assert follow(W,state)==(state,24)
    assert follow(Q,state,True)[0][1]==0 and follow(Q,state,True)[1]==17
    assert U[0]!=W[0] and len(W)==3*len(U)
    print("pumping identities P/U/W/Q, exact costs and unique decoding PASS",flush=True)

if __name__=="__main__":
    check_pump_words()
    # Use the transposed eight-block shape to keep the fine width nine.
    gap={(0,0),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2)}
    for mode,expected in [(False,(19,147)),(True,(20,3834))]:
        got=exact(gap,mode)
        assert got==expected,(mode,got)
        print("eight-block",mode,got,flush=True)
    for w,mode,h,expected in [(1,False,4,(2,98)),(1,True,4,(2,18)),
                              (2,False,7,(2,992)),(2,True,5,(2,128)),
                              (3,False,9,(2,7098)),(3,True,7,(2,1152)),
                              (4,True,8,(2,4608))]:
        r=strip(w,h+1,mode)
        assert r[h][0]==r[h+1][0] and r[h][1]==expected
        if (w,mode) in [(3,True),(4,True)]:
            assert r[h-1][1]==expected
        print("stationary continuation",w,mode,h,len(r[h][0]),expected,flush=True)
    frame={(x,y) for x in range(7) for y in range(8) if x in (0,6) or y in (0,7)}
    frame|={(1,2),(2,2),(2,4),(3,2),(3,3),(3,4),(3,5),(4,3),(4,4)}
    for mode,rows,k in FRAME_WITNESSES:
        assert witness(frame,rows,mode)==k
        print("frame witness",mode,k,flush=True)
    residual={(x,y) for x in range(9) for y in range(9)}-{(6,1),(5,2),(7,2)}
    assert witness(residual,[77894217, 0, 17975588, 71340617, 8388608, 69355812, 18092617, 0, 68176164, 19173961, 0, 76695844, 19173961, 0, 76695844, 19173961, 0, 76695844, 19173961, 0, 76695844, 19173961, 0, 76695844, 19173961, 0, 76695845],True)==159
    print("residual independent witness",159,flush=True)
    print("Finite reference checks PASS; run reader-rup.py for finite lower refutations.")
