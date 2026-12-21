import re,sys,collections
nodes={};order=[];items=[];
for s in 'ABCD':
    t=open(f'packet-{s}.md').read()
    for blk in re.split(r'\n(?=NODE: )',t):
        if not blk.startswith('NODE: '): 
            # find embedded
            continue
        # cut block at blank line followed by non-field
        lines=[]
        for ln in blk.split('\n'):
            if not ln.strip(): break
            lines.append(ln)
        nid=lines[0][6:].strip()
        if nid in nodes: print('DUP',nid,s,nodes[nid][0])
        nodes[nid]=(s,lines); order.append(nid)
    for blk in re.split(r'\n(?=ITEM: )',t):
        if blk.startswith('ITEM: '):
            lines=[]
            for ln in blk.split('\n'):
                if not ln.strip(): break
                lines.append(ln)
            items.append((s,lines))
print(len(nodes),'nodes',len(items),'items')
refs=collections.Counter()
for nid,(s,lines) in nodes.items():
    for ln in lines:
        if ln.startswith('DEPS:') or ln.startswith('ROUTES:'):
            for d in ln.split(':',1)[1].split(','):
                d=d.strip()
                if d and d!='-' and d not in nodes: refs[(d)]+=1
print('UNDEFINED',dict(refs))
EXT={'ext:demeter2012':('demeter2012proof','Theorem 1.4','HRT holds for all (2,2) configurations'),
'ext:heil1996':('heil1996linear','collinear and three-point cases','finite collinear Gabor systems, and any three time-frequency shifts, of a nonzero L2 window are linearly independent'),
'ext:linnell1999':('linnell1999neumann','main theorem','finite subsets of a full-rank lattice give linearly independent Gabor systems for every nonzero L2 window'),
'ext:okoudjou2019.thm6':('okoudjou2019extension','Theorem 6','symmetric (3,2) configurations independent under arithmetic (and in one case real-valuedness) hypotheses'),
'ext:okoudjou2019.cor2':('okoudjou2019extension','Corollary 2','boundedness of the extension-failure set'),
'ext:okoudjou2019.cor4':('okoudjou2019extension','Corollary 4','restriction principle for real-valued windows'),
'ext:demeter2010':('demeter2010linear','conjugate trick','conjugate-orbit pairing argument for two-term trigonometric polynomials'),
'ext:groc2001.metaplectic':('Groc2001','Section 9.4','metaplectic representation implements symplectic changes of coordinates by unitaries'),
'ext:mean-ergodic':('-','von Neumann mean ergodic theorem','Cesaro averages of an irrational rotation converge to the mean (not in the bibliography)')}
for k,(bib,res,stmt) in EXT.items():
    lines=[f'NODE: {k}','KIND: external',f'TITLE: {res} ({bib})',f'STATEMENT_SOURCE: external:{bib if bib!="-" else "standard"}#{res.replace(" ","-")}','PROOF_SOURCE: -',f'CONTRACT_ID: {k}','CONTRACT_VERSION: 1','SOURCE_HYPOTHESES: as in the cited result',f'SOURCE_QUANTIFIERS: as in the cited result',f'SOURCE_CONCLUSION: {stmt}','CONSTANT_SCOPE: none','FROZEN_FILE: -','FROZEN_DECL: -','FROZEN_ANCHOR_ID: -','FROZEN_ABI_SHA256: -','DEPS: -','ROUTES: -','ROUTE_FOR: -','TOPOLOGY_STATUS: PROPOSED','EXTRACTOR: orchestrator-session-01R5qLAr','REVIEWER: -','LEAN_STATUS: EXTERNAL','LEAN_REF: -','LEAN_NOTE: -','NOTE: added by the writer for citations consumed in slices A-C']
    nodes[k]=('W',lines); order.append(k)
import hashlib
mh=hashlib.sha256(open('/home/user/hrtsymlean/manifest/frozen-anchors.json','rb').read()).hexdigest()
anch=[n for n,(s,l) in nodes.items() if any(x.startswith('FROZEN_FILE: H') for x in l)]
roots=['review:two-lines','thm:32','review:real','sec1#counterexample-configs','review:extensions.compact','review:extensions.null','review:extensions.dimH','review:extensions.totally-disconnected','review:extensions.ae-independent','dz:prop2.1','Sec6','def:E','sec1#tfshift']
hdr=f"""# Proof dependency database — HRTSymLean (Guan–Okoudjou, HRT symmetric configurations)

GRAPH_VERSION: 4
ROOTS: {', '.join(roots)}
CORPUS: source/arxiv-2607.26878v2-Revision.tex sha256:01e7bf1b29b874faa6f18bd5738869cc639aa45aee24fb2eccb2d399899664f2; source/demeter-zaharescu-2012-jmaa.extracted.txt sha256:8c8ab6e56f6119ace34da38cf366ca4d58165a1213878921d0503cba593075ec (text of source/demeter-zaharescu-2012-jmaa.pdf sha256:b9d2e295742ad3d86c1728b1c08d05be8740ec9dd4a703bfec6a496174dedb1b)
CONVENTIONS: pi(a,b) = M_b T_a with (a,b) = (time, frequency) (D-1); native L2(R), points in R x R (D-1); linear independence over the Finset subtype; Theorem C split into five independent anchors (S-2); C.3 relative to Besicovitch and Marstrand (S-3, D-3 sup metric); DZ Prop 2.1 formalized for odd k, 0<alpha<1 (S-4); condition (3) with j from 1, Lemma 4.1 over all E, D (D-4); alpha, beta nonzero in the counterexample corollary (D-2); Theorem 3.1 read with Lambda_0 (W-1)
STANDING_ASSUMPTIONS: -
EXTERNAL_POLICY: cited results are EXTERNAL leaf nodes; each must be proved in Lean or bypassed by an author-approved route before a dependent node is credited, except ext:besicovitch1952 and ext:marstrand1954, which enter review:extensions.dimH as frozen hypotheses (S-3); textbook facts used in one line (Tonelli, Egorov, IVT, compact-to-Hausdorff bijection, factorization over C, isolated zeros of analytic functions) are not nodes and are named in the consuming step's NOTE; asserted but unproved bridges are steps marked SOURCE_GAP
FROZEN_ANCHORS: {', '.join(anch)}
FROZEN_MANIFEST: manifest/frozen-anchors.json | sha256:{mh}
WRITER: orchestrator-session-01R5qLAr
GLOBAL_REVIEWER: -
GLOBAL_REVIEW_REF: -

The dependency direction is `NODE -> prerequisite`. `DEPS` is conjunctive.
`ROUTES` lists alternative `KIND: route` nodes; one route is sufficient.
Lean fields are planning metadata only.

## Nodes

"""
out=hdr+'\n\n'.join('\n'.join(nodes[n][1]) for n in order)+'\n'
open('/home/user/hrtsymlean/graph/DEPGRAPH.md','w').write(out)
cov="""# Proof-source coverage manifest — HRTSymLean

CORPUS: source/arxiv-2607.26878v2-Revision.tex sha256:01e7bf1b29b874faa6f18bd5738869cc639aa45aee24fb2eccb2d399899664f2; source/demeter-zaharescu-2012-jmaa.extracted.txt sha256:8c8ab6e56f6119ace34da38cf366ca4d58165a1213878921d0503cba593075ec (text of source/demeter-zaharescu-2012-jmaa.pdf sha256:b9d2e295742ad3d86c1728b1c08d05be8740ec9dd4a703bfec6a496174dedb1b)

## Inventory

"""+'\n\n'.join('\n'.join(l) for s,l in items)+'\n'
open('/home/user/hrtsymlean/graph/DEPGRAPH_COVERAGE.md','w').write(cov)
print('anchors',len(anch),anch)
