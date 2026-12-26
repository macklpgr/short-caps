"""Tests of Section 3 of the paper on small generalized configurations, from the order of the swaps alone.
All 908 sign patterns on 6 labels, 128 random sequences of swaps on 7, 8 and 9 labels each, and one configuration on 9 labels
that no set of points realizes (non-Pappus). It checks the four rank inequalities, both sweeps with all their inequalities, and
that the two orders agree on the points that visit a common vertex. Damaged versions must fail.
    python3 orders.py run 128"""
from itertools import combinations as choose
from collections import Counter, defaultdict
from random import Random
import sys

def valid(sign,n):
    return all(sum(a!=b for a,b in zip(w,w[1:]))<=1
        for Q in choose(range(n),4) for w in [[sign[T] for T in choose(Q,3)]])

def all6():
    # Lexicographic prefixes of packets. Reject a second change as soon as seen.
    triples=list(choose(range(6),3))
    rules=defaultdict(list)
    for Q in choose(range(6),4):
        for a,b,c in choose(list(choose(Q,3)),3):
            rules[c].append((a,b))
    sig={}
    def extend(i):
        if i==20:
            yield sig.copy()
            return
        t=triples[i]
        for v in (1,-1):
            if not any(sig[a]==v!=sig[b] for a,b in rules[t]):
                sig[t]=v
                yield from extend(i+1)
    yield from extend(0)

def pappus():
    # Coordinates scaled by 210. Resolve each collinear triple independently.
    pts=dict(A=(0,210),B=(70,210),C=(210,210),a=(0,0),b=(105,0),
             c=(210,0),X=(42,126),Y=(105,105),Z=(150,90))
    names=sorted(pts,key=lambda j:100*pts[j][0]+pts[j][1])
    assert ''.join(names)=='aAXBbYZcC'
    zeros={frozenset(line):(move,d) for line,move,d in (
        ('ABC','B',1),('abc','b',1),('AbX','X',1),('aBX','X',1),
        ('AcY','Y',-1),('aCY','Y',-1),('BcZ','Z',1),('bCZ','Z',1),
        ('XYZ','Y',1))}
    def det(T,move=None,d=0):
        (x,y),(r,s),(u,v)=[(pts[i][0],pts[i][1]+d*(i==move)) for i in T]
        return (r-x)*(v-y)-(s-y)*(u-x)
    sign={}
    for t in choose(range(9),3):
        T=[names[i] for i in t]
        q=det(T)
        if not q: q=det(T,*zeros.pop(frozenset(T)))
        assert q
        sign[t]=1 if q>0 else -1
    assert not zeros and valid(sign,9)
    return sign

def wire(n,S):
    # Build precedence DAG, take lexicographically first topological sort.
    edges=list(choose(range(n),2))
    need={p:set() for p in edges}
    for (a,b,c),v in S.items():
        x,y,z=(a,b),(a,c),(b,c)
        if v>0: x,z=z,x
        need[y].add(x)
        need[z].add(y)
    out=[]
    while need:
        p=min(p for p in need if not need[p])
        out.append(p)
        del need[p]
        for v in need.values(): v.discard(p)
    return out

def insert(n,S):
    order=[]
    for a in range(n-2,-1,-1):
        yes=[p for p in order if S[(a,)+p]>0]
        no=[p for p in order if S[(a,)+p]<0]
        perm=list(range(a+1,n))
        for i,j in yes:
            k=perm.index(i)
            assert perm[k+1]==j
            perm[k:k+2]=[j,i]
        order=yes+[(a,i) for i in perm]+no
    return order

def randomword(n,R):
    perm=list(range(n))
    out=[]
    for _ in range(n*(n-1)//2):
        i=R.choice([i for i in range(n-1) if perm[i]<perm[i+1]])
        out.append((perm[i],perm[i+1]))
        perm[i],perm[i+1]=perm[i+1],perm[i]
    return out

def replay(n,edges,S=None):
    pos=list(range(n))
    tied=[]
    e=[[None]*n for _ in range(n)]
    for h,(i,j) in enumerate(edges):
        assert i<j and e[i][j]==None and pos[j]==pos[i]+1
        z=pos.copy()
        z[j]=z[i]
        tied.append(z)
        e[i][j]=e[j][i]=h
        pos[i],pos[j]=pos[j],pos[i]
    assert pos==list(reversed(range(n)))
    sig={}
    for a,b,c in choose(range(n),3):
        u,v,w=e[a][b],e[a][c],e[b][c]
        assert u<v<w or w<v<u
        sig[a,b,c]=1 if u>v else -1
    assert (S is None or sig==S) and valid(sig,n)
    return e,tied,sig

def show(S):
    return ''.join('+' if S[t]>0 else '-' for t in sorted(S))

def initial():
    S=pappus()
    for method in [insert,wire]:
        word=method(9,S)
        replay(9,word,S)
    print("non-Pappus",show(S))
    print("word",' '.join(str(i)+str(j) for i,j in word))
    corrupt=S.copy()
    for t,v in S.items():
        corrupt[t]=-v
        if not valid(corrupt,9): break
        corrupt[t]=v
    assert not valid(corrupt,9)
    print("packet control rejected",t)
def ranks(n,e):
    m=n*(n-1)//2
    # chronological h = -formal slope. Exhaust all increasing subsequences.
    X,Z,W,V=[[[0]*m for _ in range(n)] for _ in range(4)]
    for length in range(1,n):
        for path in choose(range(n),length+1):
            times=[e[p][q] for p,q in zip(path,path[1:])]
            f,g=times[0],times[-1]
            i,j=path[0],path[-1]
            if all(a<b for a,b in zip(times,times[1:])):
                X[j][g]=W[i][f]=length
            if all(a>b for a,b in zip(times,times[1:])):
                Z[j][g]=V[i][f]=length
    for M in (X,V,Z,W):
        for row in M:
            if M is X or M is V:
                for h in range(1,m): row[h]=max(row[h],row[h-1])
            else:
                for h in range(m-2,-1,-1): row[h]=max(row[h],row[h+1])
    A=max(x[-1] for x in X)
    U=max(z[0] for z in Z)
    Y=[[U-z for z in row] for row in Z]
    for i in range(n):
        for h in range(m):
            assert X[i][h]+W[i][h]<=A and V[i][h]<=Y[i][h]
    for i,j in choose(range(n),2):
        h=e[i][j]
        assert X[i][h]<X[j][h] and Y[i][h]>Y[j][h]
        assert W[i][h]>W[j][h] and V[i][h]>V[j][h]
    return A,U,X,Y,Z

def sweep(n,e,U,Y,bad=False):
    # Implement transitive closure with bitsets. pos[j][i] = # predecessors.
    pos=[]
    row={}
    for j in range(U+1):
        reach=[0]*n
        for a,b in choose(range(n),2):
            h=e[a][b]
            if Y[a][h]>j: continue
            reach[a]|=1<<b
            for p in range(a+1,b):
                if (e[a][p]>h)!=bad:
                    reach[p]|=1<<b
        place=list(range(n))
        for p in reversed(range(n)):
            for q in range(p+1,n):
                if reach[p]>>q&1:
                    reach[p]|=reach[q]
                    place[p]+=1
                    place[q]-=1
        assert sorted(place)==list(range(n)),('cycle',j)
        for p,q in choose(range(n),2):
            h=e[p][q]
            inv=place[q]<place[p]
            assert inv==bool(reach[p]>>q&1)
            assert inv or (p,q) not in row
            assert inv or Y[p][h]>j,('forcing',p,q,j)
            assert not inv or Y[q][h]<j,('late end',p,q,j)
            if inv: row.setdefault((p,q),j)
        pos.append(place)
    assert pos[0]==list(range(n)) and pos[U]==list(reversed(range(n)))
    return pos,row

def paths(n,A,U,X,Y):
    # Visit each vertex including all gap, jump and padding vertices.
    visitors=defaultdict(list)
    steps=[]
    for p in range(n):
        x=y=0
        k=[None]
        visitors[0,0].append(p)
        for a,b in [(0,Y[p][0])]+list(zip(X[p],Y[p],))+[(A,U)]:
            # y rises leaving the previous event, x rises entering this one
            assert x<=a and y<=b
            while y<b:
                y+=1
                k.append(x)
                visitors[x,y].append(p)
            while x<a:
                x+=1
                visitors[x,y].append(p)
        steps.append(k)
    return visitors,steps

def spans(n,colors,pi,cnt,mutant=False,detail=False):
    # Test every cut and every color. Monochromatic extrema remain witnesses
    # in the full cut array, so restrictions, lists and fixed-row products follow.
    for cut in range(1,n):
        by=defaultdict(list)
        for p in range(cut):
            for q in range(cut,n): by[colors[p,q]].append((p,q))
        for (M,N),red in by.items():
            cnt['arrays']+=1
            if len(red)<3: continue
            left,right=pi[M[1]],pi[N[1]]
            rows=defaultdict(list)
            cols=defaultdict(list)
            for p,q in red:
                rows[p].append(q)
                cols[q].append(p)
            for p in rows: rows[p].sort(key=right.__getitem__)
            for q in cols: cols[q].sort(key=left.__getitem__)
            for p,qs in rows.items():
                for q,ps in cols.items():
                    R=right[qs[0]]<right[q]<right[qs[-1]]
                    C=left[ps[0]]<left[p]<left[ps[-1]]
                    color=colors[p,q]
                    if R:
                        cnt['strict_row']+=1
                        cnt['row_nonred']+=int(color!=(M,N))
                        assert color[0]==M,('row',cut,p,q)
                    if C:
                        cnt['strict_col']+=1
                        cnt['col_nonred']+=int(color!=(M,N))
                        assert color[1]==N,('column',cut,p,q)
                    if R and C:
                        if detail and not cnt['double']: print('strict double',cut,p,q,(M,N),qs,ps)
                        cnt['double']+=1
                        if mutant: color=(None,None)
                        assert color==(M,N),('double',cut,p,q)
                    if color!=(M,N): cnt['active_nonred']+=1

def audit(n,word,cnt,S=None,detail=False):
    e,tied,sig=replay(n,word,S)
    A,U,X,Y,Z=ranks(n,e)
    pi,r=sweep(n,e,U,Y)
    m=len(word)
    reflected=[[None if h is None else m-h-1 for h in line] for line in e]
    rev,rr=sweep(n,reflected,A,[[A-x for x in reversed(row)] for row in X])
    sigma=[[n-1-k for k in perm] for perm in reversed(rev)]
    visit,K=paths(n,A,U,X,Y)
    colors={}
    for h,(p,q) in enumerate(word):
        row=r[p,q]
        s=A-rr[p,q]
        assert Y[q][h]<row<=Y[p][h]
        assert K[p][row]<=X[p][h]<=s<X[q][h]<=K[q][row]
        assert sigma[s][p]<sigma[s][q] and sigma[s+1][p]>sigma[s+1][q]
        colors[p,q]=((X[p][h],Y[p][h]),(X[q][h],Y[q][h]))
        cnt['pairs']+=1
    for (i,j),points in visit.items():
        for p,q in choose(points,2):
            assert (pi[j][p]<pi[j][q])==(sigma[i][p]<sigma[i][q])
    for p in range(n):
        for h,L in enumerate(tied):
            M=X[p][h],Y[p][h]
            for w in visit[M]:
                if w==p: continue
                assert L[w]!=L[p] and (L[w]<L[p])==(pi[M[1]][w]<pi[M[1]][p])
                cnt['3.2']+=1
    spans(n,colors,pi,cnt,detail=detail)
    cnt['words']+=1
    return show(sig)

def controls():
    # Mutation: reverse which intermediate labels lie below the forced edge.
    for S in all6():
        w=wire(6,S)
        e,_,_=replay(6,w,S)
        _,U,_,Y,_=ranks(6,e)
        try: sweep(6,e,U,Y,True)
        except AssertionError as ex:
            print('arrow control rejected',show(S),ex)
            break
    else: raise AssertionError('arrow mutant survived')
    # A 3 by 3 array with four red arms and an incorrect center.
    M,N=(1,1),(2,0)
    colors={(p,q): (M,N) if (p==1) != (q==4) else ((p+3,1),(q+3,0))
            for p in range(3) for q in range(3,6)}
    colors.update({t:((10+i,0),(100+i,0)) for i,t in enumerate(choose(range(6),2)) if t not in colors})
    try: spans(6,colors,[list(range(6))]*2,Counter())
    except AssertionError as ex: print('hole control rejected',ex)
    else: raise AssertionError('hole control survived')
    # Ensure both strict branches reach the actual double-span assertion.
    try: spans(6,{t:(M,N) for t in colors},[list(range(6))]*2,Counter(),True)
    except AssertionError as ex:
        assert ex.args[0][0]=='double'
        print('missing double center rejected',ex)
    else: raise AssertionError('double mutant survived')

if sys.argv[1:2]==['run']:
    assert __debug__
    initial()
    controls()
    num=int(sys.argv[2])
    for n in [6,7,8,9]:
        cnt=Counter()
        seen=set()
        R=Random(902600+n)
        if n==6:
            for S in all6():
                w=wire(n,S)
                seen.add(audit(n,w,cnt,S,True))
                other=insert(n,S)
                if other!=w: audit(n,other,cnt,S)
            assert len(seen)==908
        else:
            for i in range(num):
                seen.add(audit(n,randomword(n,R),cnt,None,True))
        print(n,'unique',len(seen),dict(cnt))
    cnt=Counter()
    S=pappus()
    for w in [wire(9,S),insert(9,S)]: audit(9,w,cnt,S)
    print('non-Pappus',dict(cnt))
