#set document(title: "Weighted missing pairs and directed triangles", date: datetime(year: 2026, month: 12, day: 22))
#let ink = rgb("#162132")
#let deep = rgb("#14395a")
#let accent = rgb("#07665f")
#let grey = rgb("#516475")
#let fine = rgb("#becdce")
#let face = "Libertinus Serif"
#let small(x) = text(font: face, size: 9pt, fill: grey, x)
#let mark(x) = text(font: face, weight: "bold", fill: deep, x)
#let endproof = h(1fr) + text(fill: accent, size: 9pt)[□]
#let tag(x) = text(font: face, fill: grey, size: 10.5pt, x)
#set page(paper: "a4", margin: (left: 25mm, right: 25mm, top: 25mm, bottom: 24mm),
  header: [
    #small[DIRECTED GRAPHS #h(6pt) / #h(6pt) EXTREMAL COMBINATORICS]
    #h(1fr)#small[22 DECEMBER 2026]
    #v(3pt)
    #line(length: 100%, stroke: .5pt + fine)
  ],
  footer: [
    #line(length: 100%, stroke: .5pt + fine)
    #v(2pt)
    #small[Weighted missing pairs and directed triangles]
    #h(1fr) #small[Preprint #h(6pt) / #h(6pt) #context counter(page).display()]
  ])
#set text(font: face, size: 12pt, fill: ink, lang: "en", hyphenate: true)
#set par(justify: true, leading: 0.69em, spacing: 0.86em)
#show heading.where(level: 1): it => block(above: 1.2em, below: .67em)[
  #text(font: face, size: 15pt, weight: "bold", fill: deep, it.body)
]
#show heading.where(level: 2): it => block(above: 1em, below: .52em)[
  #text(font: face, size: 12pt, weight: "bold", fill: accent, it.body)
]
#show raw: set text(font: "DejaVu Sans Mono", size: 8.8pt)
#show link: set text(fill: accent)
#show math.equation.where(block: false): it => box(it)
#show math.equation.where(block: true): set block(above: .72em, below: .72em)
#let ref(x) = text(fill:accent, [\[#x\]])
#let thm(t,body) = block(above: .88em, below: .94em, inset: (left: 10pt, right: 2pt, y: 1.7pt), stroke: (left: 1.25pt + accent))[#mark(t) #body]
#let num(k,x) = math.equation(block:true, numbering:_ => [(#k)], x)
#let ind = $bb(1)$
#let E = $bb(E)$
#let goal = $0.3377$
#let short = $3377/10000$
#let amb = $7/20$
#let rate = $33793/100000$
#let tr = $sans(T)$
#let blank = $B$
#let tiny(x) = text(size: 10pt, x)
#let rule = line(length:100%, stroke:.5pt + fine)

#text(size: 21.4pt, weight: "bold", tracking: -.24pt, fill: deep)[Weighted missing pairs and directed triangles]
#v(5pt)

#block(inset: (left: 11pt, right: 2pt, y: 2pt), stroke: (left: 1.6pt + accent))[
#set text(size: 11pt)
*Abstract.* In an oriented graph without a directed triangle, minimum outdegree $d$ forces at least $5 d^2/4$ unordered missing pairs. The result holds with real vertex weights. At a minimum of a quadratic form we keep both the original weights and a set of multipliers as measures on the vertices. A collection of conditional inequalities on four fixed positions gives a contradiction after adding one more position with either measure. We apply this estimate on common out-neighborhoods in a separate computation on six positions. The supremum of the minimum outdegree ratio is strictly less than #goal. The conjectured value is $1/3$. We give exact integer certificates, proofs in Lean and independent verification programs.
]

= 1. Two extremal quantities

An orientation here is a finite simple directed graph without loops or opposite arcs. Call two *distinct* vertices a missing pair if neither sends an arc to the other. Our graphs are nonempty. For weights $x_i >= 0$ write $x(S) = sum_(i in S) x_i$ and let $O_i$ and $I_i$ be the sets of successors and predecessors of vertex $i$. Write $A$ for row adjacency and $J$ for the all-ones matrix. We use
#num(1,$ B = J-A-A^top, quad U=B-I, quad d=min_i x(O_i). $)
Here $I$ is the identity. The diagonal of $B$ consists of ones. Thus $x^top U x$ counts each missing pair in both orders with weight $x_i x_j$.

#thm[Theorem A.][If the orientation has no directed triangle, then
$ x^top U x >= 5/2 d^2. $
For $d>0$ one has the strict inequality $x^top B x > 5/2 d^2$.]

For unit weights the first inequality gives the claimed count. Its value as a local estimate comes from the fact that the total weight of the ambient graph does not occur. For instance, add arbitrarily many sources pointing to the entire old graph and order the sources transitively. The extra vertices do not affect the minimum outdegree or create any missing pair.

Write $c_*$ for the supremum of $frac(delta^+ (G), |V(G)|)$ over orientations without directed triangles. Caccetta and Häggkvist #ref(1) conjectured a bound on directed girth that would give $c_*=1/3$. Theorem A strengthens the input about missing pairs to one approach to this question.

== The previous estimate

For $c_* <= b < 1$, the multiplier argument of Wu and Peng #ref(5) gives
$ x^top U x >= (1-b)/b d^2. $
See also Correia #ref(6) for the inequality with the extremal constant. Using $b=$ #rate gives a coefficient just under $1.96$. Even with the conjectured value of $c_*$ this argument gives $2$. Our proof retains the identities at the minimum as conditional equations on mixed samples. In particular, a sum indexed by one measure can be exchanged for a sum indexed by the other. The gain in Theorem A comes from applying these exchanges at many different rooted configurations.

#pagebreak()

#thm[Theorem B.][Let $c=$ #short $=$ #goal. Then $c_* < c$. On every orientation without a directed triangle, for any nonnegative weights of positive total $X$, there is a vertex $i$ with
#num(2,$ x(O_i) <= c (X-x_i). $)
If the support has at least two elements, one can take $i$ in the support and make (2) strict.]

In particular, for $n>1$ vertices, minimum outdegree at least $c(n-1)$ forces a directed triangle. In a loopless simple digraph the same hypothesis forces a digon or a directed triangle. With one vertex the weak form of (2) is sharp. We will first prove an impossibility statement for the normalized threshold $c X$. A lexicographic product and the slack in a finite set of rational inequalities give the refinements in Theorem B.

== Where the constants come from

Consider the ratios
$ K = inf (x^top U x)/d^2, quad K' = inf (x^top B x)/d^2, $
taken over the graphs of Theorem A with $d>0$. We have $K=K'$ by a transitive substitution described below. For a positive integer $r$, orient the residues modulo $3r+1$ using forward steps $1,dots,r$. Three steps cannot go around the circle. For unit weights there are $r$ successors, $r$ predecessors and $r$ missing neighbors at every vertex. Hence
#num(3,$ 5/2 <= K <= 3, quad 1/3 <= c_* < c. $)

The upper endpoint for $K$ is particularly interesting. For $n$ vertices of minimum outdegree $d$ the number of ordered missing pairs is at most $n(n-1)-2n d$. At $d>=n/3$ this is strictly smaller than $3d^2$. Thus $K=3$ would settle the directed triangle case of the conjecture. Applying Theorem A just once to the whole graph gives only $c_* <= 1/(1+sqrt(7/2))$. We will use its local form many times, on sets of different masses.

== Outline

We first prove a small auxiliary degree bound by four-position counting. Then we minimize the quadratic form with diagonal included. The multipliers of the tight constraints give a second vertex measure whose incoming masses are known at every vertex. Each measure provides inequalities after we condition on four previously drawn positions. A linear combination separates the proposed small minimum from all admissible patterns. In the second half we use Theorem A in a calculation with one probability measure and six positions.

== Reading the computations

The four- and five-position certificates together use a single small data file. It specifies both a proof that $7/20$ is an admissible value of $b$ and the multipliers for the mixed samples. The second computation uses a separate file of integers and rational parameters. The reader can verify each file by enumerating graphs on at most six vertices. We describe the signs, symmetrizations, and integer encodings explicitly. None of the searches for coefficients has to be repeated.

The strict bound on $c_*$ uses continuity in one real parameter. The integer sign calculations are all at the single rational parameter $c$.

#pagebreak()

= 2. Background and scope

For the triangle problem we compare only hypotheses on *minimum outdegree*. The additional assumption of minimum indegree at least $n/3$ changes the problem substantially. It suffices in that case to find a vertex with at least as many vertices at distance two as at distance one. In a triangle-free orientation all vertices at directed distance two from a vertex $i$ are missing neighbors of $i$, so the two distances and the predecessors of $i$ would require at least $n$ vertices distinct from $i$. The needed distance inequality now follows from the second-neighborhood theorem #ref(7), #ref(8).

== Counting small directed graphs

Our computations use the method of flag algebras #ref(2) in a finite form. Hladký, Král’ and Norin #ref(3) proved the threshold $0.3465 n$ and reported an order-six calculation of de Joannis de Verclos, Sereni and Volec at $0.3388 n$. Recent publicly available work includes the following bounds. We give dates or links in the references because the computations can change between versions.

#align(center)[
#set text(size:11.2pt)
#table(columns:(62mm,33mm,39mm),align:(left,center,left),inset:(x:5pt,y:4.8pt),stroke:none,
table.hline(stroke: .65pt + deep),
mark[Source],mark[Threshold],mark[Main sample size],
table.hline(stroke:.4pt + fine),
[Correia #ref(6)],[$0.33837 n$],[Six positions],
[Umaru #ref(4)],[$0.33823 n$],[Six positions],
[Wu and Peng #ref(5)],[$0.33793 n$],[Six positions],
[Theorem B],[#goal $n$],[Six positions],
table.hline(stroke:.55pt + deep))
]

The table lists sufficient thresholds. Some calculations give more digits. In particular, both the $n-1$ refinement and the passage from a strict bound on the supremum to finite orders appear in earlier work.

== Dependence on previous computations

The second computation uses the six-position system of Umaru and the certificate data of Wu and Peng as a starting point. We change the coefficient in the quadratic inequalities to $2/5$, change the target degree, and optimize the linear multipliers and the square factors again. The arithmetic for Theorem B is independent of the validity of the earlier numerical bounds. In particular the occurrence of #rate in the new table will only use that it exceeds the target. A minimal-color argument supplies the local degree inequalities.

The first computation has different variables. It uses two types of positions with different total masses. This permits us to retain the exact multiplier identities even after conditioning on an arbitrary configuration of four old positions. In this computation the only degree input is $7/20$, for which we give the proof.

The use of sampling with replacement is essential in each part. For example, when two positions receive the same vertex, they form a blank in the sampled orientation. This is one reason to do the minimization with $B$. The diagonal can be removed after the estimate has been proved at all finite orders. All our computations allow these repeated draws.

#pagebreak()

= 3. Sampling and a local inequality

For labels $0,dots,m-1$ and a map $f$ into the graph, record a digit $e_(i j)$ for each $i<j$. It is $1$ if $f(i) arrow.r f(j)$, $-1$ for the reverse arc and $0$ otherwise. Set $e_(j i)=-e_(i j)$ and $e_(i i)=0$. An *admissible* word has no triple with
$ e_(i j)=e_(j k)=e_(k i) != 0. $
We sometimes give each position a type indicating which measure supplies it. The word, including its types, is called a pattern. Any map into an orientation without a directed triangle gives an admissible word.

== A summation rule

Fix a finite list of measures $mu_t$. A score $L$ on typed patterns of length $m$ has integral
#num(4,$ cal(I)_m (L) = sum_(t_0,dots,t_(m-1)) sum_f L(t,e(f)) product_(i=0)^(m-1) mu_(t_i) (f(i)). $)
The measures need not be probabilities. If $pi$ permutes the positions, write $pi P$ for the pattern obtained by reading both the types and the vertices in the order $pi(0),dots,pi(m-1)$. Let $cal(S)_m L(P)=sum_pi L(pi P)$. Relabeling both indices in (4) gives
$ cal(I)_m (cal(S)_m L)=m! cal(I)_m (L). $
Thus a pointwise sign for the symmetrized score gives the same weak sign for the integral. The sign is strict if it is strict on some pattern occurring with positive weight. A pattern with repeated images uses the same rule. Symmetrization counts a pattern once for each permutation realizing it.

== A region determined by roots

Take a nonempty set $S$ of vertices, called roots. Define
#num(5,$ C(S)= inter.big_(a in S) O_a, quad
 R(S)= {v : O_v inter S = emptyset} without C(S). $)
Every successor of every vertex of $C(S)$ belongs to $C(S) union R(S)$. Indeed, if $a arrow.r i arrow.r j$ with $a in S$ and $i in C(S)$, then $j$ cannot send to $a$.

Suppose also that there exists a witness $w$ such that every $a in S$ either equals $w$ or sends to $w$. The same containment holds for the successors of $w$. If $a=w$, the exclusion of opposite arcs gives it. This observation will matter when the common set has zero measure. A root receiving an arc from each of the other roots is one possible witness.

#thm[Region inequality.][Let $mu$ be a nonnegative measure. Suppose each vertex of positive mass in $C=C(S)$ has outgoing mass at least $a$. If $mu(C)>0$, assume some such vertex has outgoing mass inside $C$ at most $b mu(C)$. If $mu(C)=0$, assume there is a witness of outgoing mass at least $a$. Then
#num(6,$ mu(R(S))+b mu(C(S))>= a. $)]
In the positive case count the successors of the indicated internal vertex, and in the zero case count those of the witness. The containment established above gives (6) in either case. #endproof

#pagebreak()

= 4. A four-position bound

We first supply a common input for both directions of the graph. The arrangement of this short flag calculation is motivated by #ref(3). All the integers needed for it are on the next page.

#thm[Lemma 1.][For a nonnegative measure $mu$ of positive total on an orientation without directed triangles there is an $i$ of positive mass with
$ mu(O_i) <= (7/20) mu(V). $]

*Proof.* Work on a counterexample of smallest positive support and rescale to total one. At each sampled vertex the outgoing mass is at least $7/20$. If two sampled vertices $a,b$ satisfy $a arrow.r b$, the common successor set of $a,b$ omits $a$. We may apply minimality on this set if it has positive mass. Vertex $b$ is a witness if it has zero mass. Hence in the notation of (5) we have
#num(7,$ 20 mu(R({a,b}))+7 mu(C({a,b})) >= 7. $)

For a nonempty word $v$ of digits define $L(v)$ to be $0$ if a digit is $-1$, $7$ if all digits are $1$, and $20$ otherwise. Thus if the digits describe the arcs from the active roots to a fresh draw, $L$ equals $20$ times its indicator of membership in $R$ plus $7$ times its indicator of membership in $C$.

Take four independent draws indexed from zero. Put $a=e_(0 1)$, $b=e_(0 2)$, $d=e_(1 2)$, $e=e_(0 3)$, and $f=e_(1 3)$. Write $#ind [E]$ for the indicator of a condition $E$. Take two nonnegative functions $D(a,b,d), P(a,b,d)$ and an integer column vector $q(b,d)$. Define
#num(8,$
  F =& D(a,b,d) (20 dot #ind [e=1]-7) \
     &+ #ind [a=1] P(a,b,d)(L(e,f)-7) \
     &+ 20 dot #ind [a=-1] q(b,d)^top q(e,f).
$)

The first two lines have nonnegative conditional expectation given positions $0,1,2$. For the first use the degree bound assumed at position zero, and for the second use (7). Given just positions $0,1$, the last line has nonnegative expectation because the two remaining draws are independent with the same law. Its conditional mean is the factor $20 dot #ind [a=-1]$ times the squared norm of the conditional mean of $q(b,d)$.

For the integers on the next page the sum $cal(S)_4 F$ is strictly negative on every admissible pattern. By (4) its expectation is $24$ times that of $F$, a contradiction. #endproof

== Why these three terms suffice

The first two terms allow an arbitrary nonnegative multiplier at each triple of old positions. For the square, only the first two positions are held fixed. There is no test of the arc between positions two and three in (8). This omission is important for the factorization of the expectation. That arc still constrains the word on which the symmetrized score is tested.

Everything in this proof is unchanged by reversing the orientation before applying the lemma. We shall use it once on each of two different measures, with opposite directions.

#pagebreak()

== Integer certificate for Lemma 1

Order the nine pairs $(b,d)$ lexicographically using the digit order $0,1,-1$ in each coordinate. Use that order for the rows of Table 1 and for the columns of Table 2. All entries of $P$ with $a != 1$ are zero. Indexing of pairs in the tables starts at one.

#mark[Table 1.] Values of $D$ by first digit, followed by $P$ for first digit $1$.
#align(center)[
#set text(size:10.6pt)
#table(columns:(18mm,26mm,26mm,26mm,26mm),align:right,inset:(x:4pt,y:5.35pt),stroke:none,
table.hline(stroke:.55pt+deep),
[Pair],[$D$ at $0$],[$D$ at $1$],[$D$ at $-1$],[$P$ at $1$],
table.hline(stroke:.4pt+fine),
[$1$], [$22413$], [$310949$], [$1571320$], [$6359$],
[$2$], [$0$], [$0$], [$1206431$], [$964252$],
[$3$], [$1299$], [$582850$], [$2151119$], [$960720$],
[$4$], [$0$], [$222808$], [$0$], [$393116$],
[$5$], [$0$], [$0$], [$0$], [$5408$],
[$6$], [$676455$], [$339112$], [$0$], [$2238798$],
[$7$], [$0$], [$1405848$], [$285125$], [$491718$],
[$8$], [$0$], [$0$], [$0$], [$0$],
[$9$], [$1206431$], [$1141639$], [$1324011$], [$5412$],
table.hline(stroke:.55pt+deep))
]

#mark[Table 2.] Each column is the vector $q(b,d)$ in (8).
#align(center)[
#set text(size:10.6pt)
#table(columns:(14mm,)*9,align:right,inset:(x:4pt,y:5.35pt),stroke:none,
table.hline(stroke:.55pt+deep),
[1],[2],[3],[4],[5],[6],[7],[8],[9],
table.hline(stroke:.4pt+fine),
[$2$], [$1$], [$7$], [$7$], [$4$], [$0$], [$1$], [$6$], [$4$],
[$9$], [$-1$], [$-4$], [$-6$], [$10$], [$0$], [$1$], [$-5$], [$9$],
[$31$], [$12$], [$-52$], [$34$], [$-48$], [$0$], [$-79$], [$24$], [$41$],
[$-216$], [$-210$], [$-180$], [$113$], [$252$], [$0$], [$-118$], [$61$], [$-64$],
[$-13$], [$-154$], [$62$], [$249$], [$-85$], [$0$], [$31$], [$-348$], [$94$],
[$197$], [$-592$], [$52$], [$-136$], [$-212$], [$0$], [$127$], [$244$], [$55$],
[$-363$], [$126$], [$-415$], [$70$], [$-177$], [$0$], [$582$], [$159$], [$482$],
[$659$], [$98$], [$-517$], [$548$], [$81$], [$0$], [$489$], [$81$], [$-640$],
table.hline(stroke:.55pt+deep))
]

== Finite check

Loop over the $3^6$ digit strings on the six pairs. Discard the strings containing a cyclic triangle, leaving $549$ labelled patterns in $32$ isomorphism classes. In each case sum (8) over the $24$ orders, using $e_(j i)=-e_(i j)$ when a pair is reversed. The largest sum is $-8051$. For the empty graph all $24$ summands are $-7 dot 22413$.

The formal computation adds one to (8) before summing and verifies nonpositivity. The small shift gives a uniform strictly positive contribution to the expectation in the proof by contradiction. Both sign tests can be checked with integer arithmetic alone.

#pagebreak()

= 5. A minimum with two measures

We prove the strict assertion of Theorem A first. Divide all the weights by $d>0$. We must exclude a feasible point of value at most $5/2$ in
#num(9,$ "minimize" quad H=x^top B x quad "subject to" quad x>=0, quad A x>=bold(1). $)
The last inequality holds at every vertex, even a vertex to which $x$ assigns zero weight. We may choose a counterexample with as few vertices as possible, and fix its graph.

We can minimize on the full feasible set. Indeed, truncating every coordinate at one preserves all the constraints. If a row uses a truncated coordinate, that coordinate still contributes one. As $B$ has nonnegative entries, truncation cannot increase the objective. The resulting closed feasible subset of a cube is compact. Choose a minimizer $x$. All its coordinates are positive. Otherwise restriction to the positive support gives a smaller counterexample with the same objective value. If one starts with an arbitrary counterexample and restricts to a support, one must minimize again on the smaller graph before using first variations.

== The multipliers

#thm[Lemma 2.][At such a minimum there is a vector $p>=0$ with
#num(10,$ A^top p=B x, quad p_i ((A x)_i - 1)=0 quad (i in V). $)
In particular, $sum_i p_i = H$.]

This is the multiplier step of #ref(5), applied with our diagonal convention. We include a direct projection argument because the objective in (9) need not be convex and the diagonal is useful later.

*Proof.* Write $X=sum_i x_i$ and let $T$ be the set of tight rows of $A x>=bold(1)$. Choose $p$ minimizing $norm(A^top p-B x)^2$ in the compact box with $0<=p_i<=X$ for $i in T$ and $p_i=0$ elsewhere. Put $z=A^top p-B x$. Varying a single coordinate of $p$ gives the following two conclusions on $T$,
$ p_i < X quad ==> quad (A z)_i >=0, quad
   p_i > 0 quad ==> quad (A z)_i <=0. $

The first conclusion also holds at $p_i=X$. For every successor $j$ of $i$ we have $(A^top p)_j >= p_i=X >= (B x)_j$, so $z_j>=0$ throughout that row. We obtain $A z>=0$ on $T$ and $p^top A z=0$.

Since $x$ is positive and all other row constraints have positive slack, $x+t z$ is feasible for all sufficiently small $t>=0$. The right derivative of the objective in (9) at zero gives
$ 0 <= z^top B x=z^top (A^top p-z)=-norm(z)^2. $
This proves (10). Multiplying by $x$ gives $H=x^top B x=p^top A x=sum_i p_i$, as every row of positive multiplier is tight. #endproof

#pagebreak()

== A local inequality for the reverse direction

Put $b_0=7/20$ and $a_0=1-b_0=13/20$. Write $B_i=V without (O_i union I_i)$, so that $i in B_i$. Throughout this section $H<=5/2$.

#thm[Lemma 3.][For every vertex $i$,
#num(11,$
  x(B_i)+b_0 x(O_i) &>= 1, \
  p(B_i)+b_0 p(I_i) &>= a_0 .
$)
For any nonempty $S$ with a witness in the sense of Section 3,
#num(12,$ x(R(S))+ b_0 x(C(S)) >=1. $)]

*Proof.* For (12) use (6) with the measure $x$ and Lemma 1 restricted to $C(S)$. The row lower bound is one everywhere. The first inequality of (11) is (12) for $S={i}$.

By (10),
#num(13,$ p(I_i)=x(B_i) >= x_i>0. $)
If $p_i>0$, then $x(O_i)=1$, so (11) in the forward direction shows that $p(I_i)>=a_0$. Thus the minimum outgoing mass in the reversed graph, on the positive support of $p$, is at least $a_0$.

Now fix *any* $i$, possibly with $p_i=0$. Its outgoing set $I_i$ in the reversed graph has positive $p$-mass by (13). Apply Lemma 1 in this reversed graph to $p$ restricted to $I_i$. At a selected vertex of positive mass, count internal successors and successors outside $I_i$ separately. All the latter lie in $B_i$, by the triangle exclusion. This is (6) with one reversed root, and proves the second inequality of (11). #endproof

This last use of the diagonal avoids a support qualification at the reversed root. The step would need additional care for the matrix $U$ when $i$ has no missing neighbors.

== What a single application gives

We can now see the estimate preceding Theorem B in the method of #ref(5). Apply Lemma 1 to $p$ in the reversed orientation. Since $p$ is nonzero, it gives $p(I_i)<=b_0 H$ for some $i$ of positive multiplier. Our lower bound at that vertex gives
$ H >= (1-b_0)/b_0 = 13/7. $
A stronger ambient bound would improve this computation, but the most it could yield with this argument is $2$. We will reach $5/2$ while keeping the same auxiliary value $b_0$.

The use of both measures is most transparent in (13). Suppose a sampled vertex is fixed, together with any description of its relations to other sampled vertices. A fresh position sampled with measure $p$ contributes $p(I_i)$ to the event of pointing to that vertex. A fresh position sampled with measure $x$ contributes exactly the same mass to the event of having a blank relation to it. Equality holds *before* summing over the old positions. Consequently we can use different signed multiples of this equality on every pattern of old positions.

#pagebreak()

= 6. Four fixed positions and a fifth draw

Use (4) with two types, $0$ for $x$ and $1$ for $p$. For each admissible pattern $P$ on four positions let $h$, $l_i$, $b_i$, $r_i$ and $a_S$ be integers depending on that *ordered* pattern. Here $i in {0,1,2,3}$ and $S$ ranges over the fifteen nonempty sets of positions. The following are all the restrictions on these integers.

- $h$, $r_i$ and $a_S$ are nonnegative.
- $l_i$ is nonnegative at type $0$ and unrestricted at type $1$. Each $b_i$ is unrestricted.
- For $a_S != 0$ there must be some $j in S$ receiving an arc from every other position of $S$. In particular any singleton is permitted.

Missing records have all entries zero. At a realization $f$ of $P$, write $O(i),I(i),B(i)$ for the three sets at $f(i)$, and use $C_S,R_S$ for (5) on the image of $S$. Define
#num(14,$
  T(P,f) =& h(50-20H) + 20 sum_i l_i (x(O(i))-1) \
  &+20 sum_i b_i (p(I(i))-x(B(i))) \
  &+sum_i r_i (20p(B(i))+7p(I(i))-13) \
  &+sum_S a_S (20x(R_S)+7x(C_S)-20).
$)

#thm[Lemma 4.][If $f$ has positive weight for its specified types in (4), then $T(P,f)>=0$.]

*Proof.* The first term is nonnegative by the proposed upper bound $H<=5/2$. A negative $l_i$ requires $p_(f(i))>0$ because position $i$ has type $1$ and the weight of the realization is positive. The corresponding outgoing mass equals one by (10). Every other outgoing term is nonnegative by feasibility. The terms with $b_i$ vanish by (13). The remaining terms are nonnegative by (11) and (12), using the indicated position $j$ for the witness. #endproof

Conditional on the four old positions, each mass in (14) is a sum over a single new position. The two different measures at the new position are particularly helpful for the terms involving $b_i$. No normalization depending on $X$ or $H$ is necessary. We now give the precise expansion.

== A record with two different types

Consider types $(0,0,1,1)$ and only one arc, from position $1$ to position $3$. The record used below has $l_2=-3190233$ and $l_3=-3794795$. Both coefficients are allowed by the tight-row condition. The set ${1,3}$ has coefficient $46$. The second endpoint is its witness, so its term in (14) has the required sign. A pair such as ${0,3}$ has no such witness in the pair and receives coefficient zero.

The same vertex may occur at an $x$-position and a $p$-position. If so, its multiplier is positive whenever this realization has positive weight. This creates no exception to the argument for the signs of the $l_i$.

#pagebreak()

== The two integer scores

The part of (14) that uses just four positions is
#num(15,$ D_4(P)=50 h-20 sum_i l_i -13 sum_i r_i -20 sum_S a_S . $)
The factor $H$ in the first term of (14) is the mass of $p$, so its contribution uses a fifth position.

For a pattern on five positions, use the multipliers at the restriction $P$ to the first four. Let $v_i=e_(i 4)$ for $i<4$, and use the digit function $L$ from Section 4 on the subword $v_S$. Define the score $D_5$ by the type of the last position. For type $0$, use
#num(16,$
 D_5(P,0,v)= 20 sum_i (l_i #ind [v_i=1]-b_i #ind [v_i=0]) + sum_S a_S L(v_S).
$)
For type $1$, use
#num(17,$
 D_5(P,1,v)= -20 h + sum_i (20 b_i #ind [v_i=-1]+r_i L(-v_i)).
$)

In the last line reversal matters. A contribution of $7$ occurs in $L(-v_i)$ when the fresh vertex sends to the old one. This is the incoming mass under $p$ in (11). The contribution of $20$ is exactly the blank relation. For type $0$ and $a_S$ we use the original direction, so a contribution of $7$ requires every member of $S$ to point to the new vertex.

Summing (14) over all types and all realizations with the four-position weights gives
#num(18,$ cal(I)_4(D_4)+cal(I)_5(D_5)>=0. $)
Indeed, fix any realization of positive weight. Adding (15) and the sums of (16) and (17) over the fresh vertex, with measures $x$ and $p$ respectively, recovers (14) exactly. Realizations of zero weight contribute nothing. Now apply Lemma 4.

#thm[Finite assertion I.][There are integers of the specified signs such that on every admissible typed pattern of the appropriate size,
#num(19,$ cal(S)_4 D_4 <0, quad cal(S)_5 D_5 <=0. $)]

The strict inequality is needed at only one order. Here every normalized feasible point has positive four-position mass because $X>0$. Once we have (19), the first integral in (18) is strictly negative and the second is nonpositive. This will exclude the minimum in (9).

== A check of the scaling

Take four positions of type $0$ with all digits zero. The record has $h=1258560$, $l_3=3146260$, $r_3=41$, $a_({3})=141$ where the last subscript denotes the singleton set. All other $l_i,r_i,a_S$ vanish. The four $b_i$ sum to $177$. This gives
$ D_4=50 dot 1258560-20 dot 3146260-13 dot 41-20 dot 141=-553. $
For a blank extension the two possible fifth scores are $20(141-177)=-720$ and $20(41-1258560)=-25170380$. Individual records need not have negative scores in general. The sign test sums over all orders of the positions.

#pagebreak()

== Verification of finite assertion I

The file #raw("weights.json") contains Tables 1 and 2 in the fields #raw("prior") and #raw("squares"). The field #raw("roots") gives the data for (19). Each entry has seven fields
$ (t,e,h,l,b,r,a). $
The first two are the four types and the six signed digits in pair order $01,02,12,03,13,23$. The next field is a single integer. The next three lists are in position order. The last list is indexed by $sum_(i in S) 2^i$ in increasing order from one to fifteen. Use the record at precisely this labelled pattern, assigning zero to patterns without records.

There are $426$ records. Check admissibility, uniqueness of the keys $(t,e)$, and the three restrictions on page 9. There are $8883$ nonzero multipliers in total. By field the counts are $426,1632,1704,1568,3553$, respectively. In the last count the contributions from sets of sizes one through four are $1564,1386,524,79$.

The rest of the check uses only (15)–(17). For each of $m=4,5$ perform the following finite summation.

+ List the $3^(binom(m,2))$ words in signed digits. Reject any word containing three equal nonzero digits around a directed cycle of length three.
+ For each retained word and each of the $2^m$ assignments of types, start a sum at zero. For each permutation $pi$ look up the key on the first four positions in that order, reversing the digit sign for reversed pairs. At order four add (15). At order five use the remaining position to compute its type and its four incident digits in that order. Add (16) or (17) according to this type.
+ Record the greatest sum. To save work one can skip any typed pattern that is a relabeling of one already tested. The sum is constant on the full orbit, even when some orderings give the same term.

#align(center)[
#set text(size:11pt)
#table(columns:(22mm,36mm,28mm,28mm,29mm),align:right,inset:(x:4pt,y:5pt),stroke:none,
table.hline(stroke:.55pt+deep),
[$m$],[Labelled],[Orbits],[Maximum],[Zero orbits],
table.hline(stroke:.4pt+fine),
[$4$],[$8784$],[$426$],[$-3$],[$0$],
[$5$],[$977120$],[$8992$],[$0$],[$1$],
table.hline(stroke:.55pt+deep))
]

The sole zero orbit is the transitively ordered tournament with all positions of type $0$. For example, the maximum at order four is attained by types $(1,1,0,0)$ with all six digits $-1$. The file #raw("verify_weights.py") computes these maxima. A separate verification in #raw("FiveHalves.lean") proves the required inequalities by integer reduction. This proves (19) and hence excludes the proposed feasible point of (9). #endproof

It follows by undoing the normalization that $x^top B x > (5/2)d^2$ whenever $d>0$. The strictness here concerns the form with the diagonal included. We turn to distinct missing pairs.

#pagebreak()

= 7. Removing the diagonal

*Conclusion of the proof of Theorem A.* If $d=0$, the claim about $U$ follows from entrywise nonnegativity. Suppose $d>0$. Replace each vertex $i$ by $m$ vertices of weight $x_i/m$, ordered as a transitive tournament. Retain all the arcs between different parts prescribed by the old orientation. Any triangle on three parts would project to a directed triangle. A triangle meeting just two parts is impossible by uniformity of the arcs between them.

Every new vertex has at least the outgoing mass of its original vertex. A blank in the new form with diagonal either joins two distinct parts with no arcs between them or is a diagonal pair of a single new vertex. Hence by the strict estimate just proved,
#num(20,$ x^top U x + 1/m sum_i x_i^2 > 5/2 d^2. $)
Let $m$ tend to infinity. This proves Theorem A. The same construction, together with $U<=B$ entrywise, proves $K=K'$ in Section 1. #endproof

= 8. A finite regular model

We now turn to Theorem B. Fix $c$ as on page 2. We first exclude any probability distribution $x$ on the vertices of a triangle-free orientation with
#num(21,$ x(O_i)>=c quad "for all" i. $)
For the reduction below, only $0<c<1$ is needed. A proper coloring assigns different colors at the ends of every arc.

#thm[Lemma 5.][If (21) is possible, there is a finite triangle-free orientation with a probability distribution $x$ having both of the following properties.

(i) Every vertex, even of zero weight, has outgoing mass exactly $c$.

(ii) For any $a$ and any $W subset.eq O_a$ with $x(W)>0$, some $i in W$ satisfies $x(W inter O_i)<c x(W)$.]

*Proof.* Among all examples of (21), choose one admitting a proper coloring with the smallest number of colors. Write $y$ for its weights and set $rho_i=c/y(O_i)$. Split each vertex $j$ into copies indexed by binary vectors $epsilon in {0,1}^V$. Give $(j,epsilon)$ weight $y_j$ times the probability of $epsilon$ under independent coordinates with success probabilities $rho_i$. Keep an arc
$ (i,eta) arrow.r (j,epsilon) quad "exactly if" quad i arrow.r j " and " epsilon_i=1. $
The copy at the receiving end determines whether the arc is kept. Each copy of $i$ has outgoing mass $rho_i y(O_i)=c$, irrespective of $eta$. The weights sum to one. The projection preserves arcs, so the new orientation is triangle-free and the coloring pulls back.

Now $W$ in (ii) omits the color of $a$. If (ii) fails, restrict to $W$ and divide its weights by $x(W)$. We get an example of (21) using fewer colors. #endproof

#pagebreak()

== Two inequalities at a common out-neighborhood

Assume (21), and use the model supplied by Lemma 5. Take a nonempty set $S$ with a witness, as in Section 3. For $C=C(S)$ and $R=R(S)$ write
#num(22,$
  u=x(C), quad t=x(R), quad chi=sum_(i,j in C) x_i x_j B_(i j).
$)
Here $chi$ includes coincident draws. Fix $b=$ #rate. The only comparison we need about this parameter is $b>=c$. In fact, the next lemma holds for any such $b$.

#thm[Lemma 6.][In the model of Lemma 5 we have
#num(23,$ f=t+b u-c >=0, $)
and for any real $r>=0$,
#num(24,$ g_r=2/5 chi + 2r(t-c)+r^2 >=0. $)]

*Proof.* The first inequality is (6) with $a=c$. For $u>0$, Lemma 5(ii) applies since $S$ contains a vertex $a$ with $C subset.eq O_a$. For $u=0$ the witness has outgoing mass $c$ and we get $t>=c$.

If $t>=c$, all three terms of (24) are nonnegative. Otherwise $u>0$. Every vertex of $C$ has outgoing mass $c$, entirely in $C union R$. Thus the minimum outgoing mass inside the orientation on $C$ is at least $c-t$. Apply Theorem A on that orientation to obtain
$ 2/5 chi >= (c-t)^2. $
It follows that $g_r >= (c-t-r)^2$, as claimed. #endproof

== A set of one root

For a single root $i$, $u=c$ and $R=B_i$. Formula (23) gives $x(B_i)>=(1-b)c$. Taking $r=b c$ in (24) gives
$ 2/5 chi >= 2 b c(c-x(B_i)) - b^2 c^2. $
In particular at equality in (23) we would have $chi >= (5/2)b^2 c^2$. This describes a restriction on two further vertices inside $O_i$. The linear inequality alone imposes no direct test on the pair they form.

The calculation that follows uses several choices of $r$. The role of a fixed $r$ is to make (24) an expectation with just two fresh draws. In the linear term one can use the first fresh draw alone because the second has total mass one. Treating $r$ as a function of the old configuration would also be valid. In the certificate it is fixed separately for each record.

Equations (23) and (24) may be multiplied by any nonnegative function of the fixed positions. We exploit this both for indicators of configurations and for squares of conditional averages. The next section specifies exactly how many fresh draws are used in each case.

#pagebreak()

= 9. The six-position calculation

Take six independent draws, of law $x$, in order from position $0$ to position $5$. All six positions now have the same type. We assign a score $F$ to the resulting word, with one summand for each record in #raw("degree.json"). The last zero, one or two positions of each record are reserved for a local inequality.

== Rooted configurations

A record specifies $k$ roots in the first $k$ positions, an active count $o<=k$ and a length $ell>=k$. A label specifies all pair digits on $ell$ positions. The first $k$ positions have fixed order. Any permutation of the $ell-k$ other positions is allowed in a match. For label $a$ let
$ H_(a) (y,z) = #ind ["the roots " y " and extension " z " match label " a]. $
Here $y$ and $z$ are ordered lists of lengths $k$ and $ell-k$. The permutation condition is existential. In particular an automorphism of the extension never increases the indicator.

Labels in one record have the same restriction to the roots and disjoint sets of matches. The active set $S$ is the image of the first $o$ roots. Every record using (23) or (24) has $o>0$ and a position among the $k$ roots receiving arcs from all active positions other than itself. If a label matches, that position supplies a witness. This convention permits the witness to lie outside the active set. Repeated images present no difficulty since every required arc has distinct ends.

== The four factors

Use $v$ for the first reserved draw, $w$ for the second when needed. We use a factor $P$ from the following list. In this display $y_0$ denotes the vertex at position zero.
#num(25,$
 P_0 &= 1, \
 P_d &= #ind [y_0 arrow.r v]-c, \
 P_f &= #ind [v in R] + b #ind [v in C]-c, \
 P_g &= 2/5 #ind [v in C, w in C, B_(v w)=1] +2r(#ind [v in R]-c)+r^2 .
$)
The sets $C,R$ are defined by $S$. Even if a record fails to match, membership in those sets is determined by the arcs from and to the active roots. The blank in $P_g$ is tested by a single digit, also for $v=w$.

On conditioning on all roots, $P_d$ has expectation zero by Lemma 5(i). On matching roots the two bottom factors have expectations $f$ and $g_r$ and are therefore nonnegative in expectation by Lemma 6. Only the first factor can be used with $k=0$.

We leave the dependence on $r$ implicit in $P_g$. Each record that uses $P_g$ contains its own rational value of $r$. The values range from $1/320$ to $25/224$.

#pagebreak()

== Linear and quadratic multipliers

In the linear case, draw one list $z$ of length $ell-k$ after the roots and take the contribution
#num(26,$ P sum_a L_a H_(a) (y,z). $)
Here $L_a$ is a signed coefficient if $P=P_d$, and is nonnegative otherwise. In the square case, draw *two* successive lists $z,z'$ each of length $ell-k$ after the roots. Use a list of real rows $(Q_(j a))_a$ and take the contribution
#num(27,$ P sum_j (sum_a Q_(j a) H_(a) (y,z)) (sum_a Q_(j a) H_(a) (y,z')). $)
Both lists use the same ordered roots. No arc joining the two lists is tested in (27). If $m$ positions are reserved for $P$, we have $ell+m=6$ for (26) and $2ell-k+m=6$ for (27). Thus the reserved positions are always disjoint from the lists of positions used by the multipliers.

The following table gives the record codes and counts. In the fourth row, zero roots gives two independent samples on three positions each.

#align(center)[
#set text(size:11pt)
#table(columns:(20mm,30mm,24mm,31mm,16mm,23mm),align:center,inset:(x:4pt,y:5.6pt),stroke:none,
table.hline(stroke:.55pt+deep),
[Code],[Multiplier],[Factor],[Root counts],[$m$],[Records],
table.hline(stroke:.4pt+fine),
[#raw("d")],[(26)],[$P_d$],[$1$],[$1$],[$1$],
[#raw("i")],[(26)],[$P_f$],[$2,3,4,5$],[$1$],[$25$],
[#raw("c")],[(26)],[$P_g$],[$3,4$],[$2$],[$24$],
[#raw("S")],[(27)],[$P_0$],[$0,2,4$],[$0$],[$35$],
[#raw("I")],[(27)],[$P_f$],[$1,3$],[$1$],[$5$],
[#raw("C")],[(27)],[$P_g$],[$2$],[$2$],[$7$],
table.hline(stroke:.55pt+deep))
]

#thm[Lemma 7.][The sum $F$ of the $97$ record contributions satisfies $#E F>=0$ in the model of Lemma 5.]

*Proof.* Condition on the roots. If their pattern fails the root restriction, every indicator is zero. Otherwise the reserved draws are independent of the remaining lists. For (26) the result follows from the signs specified above, since the one case allowing signed multipliers has a factor of conditional mean zero. For (27) the conditional mean of the multiplier is
$ sum_j (sum_a Q_(j a) #E [H_(a) (y,z) bar.v y])^2 . $
Multiply this by the nonnegative conditional mean of $P$ to get the claim. #endproof

All uses of (25) thus need only the four elementary conditional expectations. The rest of the argument is a finite inequality on words.

#pagebreak()

== Data for the calculation

The header fields #raw("target"), #raw("prior") and #raw("alpha") give $c,b,2/5$ as numerator and denominator pairs. The field #raw("scale") gives $M=10^24$. The other integer in the header is the sample size $6$. The field #raw("terms") is a list of records
$ ("code", k, o, ell, [r_1,r_2], "labels", "rows"). $
Here $r=r_1/r_2$, with $r_2>0$. Use $r=0$ if the factor is independent of the parameter.

For the labels we keep the convention of #ref(4) and #ref(5). Order the pairs $(i,j)$, $0<=i<j<ell$, lexicographically, starting with pair number zero. A label is the sum over all pairs of $4^a$ times a digit, where $a$ is the pair number. A blank gives digit zero, an arc from $i$ to $j$ gives one and an arc from $j$ to $i$ gives two. Thus $-1$ in the signed convention becomes $2$. Note in particular the change in pair order from the first file.

For (26) the field #raw("rows") has one row of integers in label order. Divide by $M$ to get the $L_a$. For (27), each row begins with a multiplicity, equal to one in this file. The remaining entries are in label order. Divide by $10^12$ to get the $Q_(j a)$. There are $5703$ linear coefficient slots and $106876$ square-factor slots, counting zeros and omitting the multiplicities.

== Examples of the encoding

For $ell=3$ the pairs are $01,02,12$. In the record with $k=0$, the six labels are $0,1,5,6,10,21$. They describe respectively the empty graph, a single arc, an out-star, a directed path, an in-star and the transitive tournament. The two lists in (27) have length three, so an ordering of a fixed six-vertex word gives one label $a$ on positions $0,1,2$ and another label $a'$ on positions $3,4,5$. Its contribution to $M F$ from this record is the dot product of the two corresponding integer columns.

For a local example take the record of code #raw("c") with $k=o=ell=4$, label $362$ and $r=1/96$. The six digits, in increasing order of pair number, are $2,2,2,1,1,0$. All three other roots send to position zero. The active set consists of all four roots, so this is a witnessed record. On a match, the remaining two positions are used in $P_g$. In particular the blank term requires *both* remaining vertices to receive arrows from all four roots.

== Integer arithmetic

For a direct check let $D$ be the least common multiple of the denominators of $c,b,2/5$ and all the $r$. Then $M D^2 F$ is integer valued on every word. The verifier can instead use the least common multiple of the denominators actually occurring after expanding (25). These choices only affect the positive factor used for clearing denominators.

#pagebreak()

== Checking the sign

#thm[Finite assertion II.][For every admissible word $W$ on six positions,
#num(28,$ 1/720 cal(S)_6 F(W) < 0. $)]

We give the enumeration and the maximum. The file #raw("verify_degree.py") implements the check below. In particular, it recomputes the graph classes and all column products.

+ Decode each label and expand it to the set of distinct words obtained by permuting its last $ell-k$ positions. Check the common restriction to the roots, the disjointness in each record and the witness rule for both local factors. Check the signs of the linear multipliers and the dimensions of all rows.
+ Prepare a lookup table for each record. For (26) the entry is the corresponding integer multiplier, defaulting to zero. For (27) use the dot products of columns for all pairs of matches. The table for this record looks only at the two sets of pairs internal to its two rooted words. In both cases the reserved positions are read separately.
+ Generate the $3^10$ words on five positions and test admissibility. Among the $30535$ retained words, choose the least word under all relabelings from each of the $317$ orbits. At each of the $317$ choices append $3^5$ possible final columns. Reject those making a triangle. On encountering any new six-position word, visit its whole orbit, counting each distinct word once. Mark these words as seen.
+ For each such orbit, sum the integer scores. Divide by the orbit size and the positive factor clearing the denominators. Since the stabilizers of all words in the orbit have the same order, this gives the left side of (28).

This enumeration is exhaustive. Deleting any one vertex of a six-position word and relabeling the remaining five vertices to their representative realizes that word up to permutation in the extension step. Distinct orbits are disjoint. The check visits $4168935$ distinct labelled words in $6583$ orbits. The greatest average score is
#num(29,$ -frac(136732800417346003202224801,7225344000000000000000000000000000000) . $)
In particular the comparison with zero can be made before any division. This proves (28). #endproof

== Excluding the regular model

If (21) holds, apply Lemma 5 and take six independent draws in its model. By (4) and (28) their score has strictly negative expectation. This contradicts Lemma 7. Thus there is no model of (21). This already gives a vertex of outgoing mass strictly less than $c$ in every triangle-free orientation with probability weights.

For the statement about a supremum we must still rule out approaching the threshold through a sequence of finite examples.

#pagebreak()

= 10. Uniformity and the finite-order conclusion

Write $cal(U)(a)$ for the assertion that in every finite triangle-free orientation with probability weights there is a vertex of outgoing mass strictly less than $a$. The conclusion of Section 9 is $cal(U)(c)$.

#thm[Lemma 8.][There exists $a$ with $0<a<c$ and $cal(U)(a)$.]

*Proof.* Hold $b$, all the multipliers and all tangent parameters $r$ fixed, and replace $c$ in (25) by a variable $s$. On each of the finitely many admissible words the symmetrized score is affine in $s$. By (28) these scores all stay negative for $s$ sufficiently close to $c$. Choose one such $a$ with $0<a<c$. The proof in Sections 8 and 9 works with this parameter, since it also satisfies $a<=b$. #endproof

For an integer version take the old denominator $D$ on page 16. At the original parameter let $N(W)$ denote $5 M D^2 cal(S)_6 F(W)$. Let $N_1(W)$ be the same integer at $c-1/D$. Replace $D$ by $h D$ and the degree numerator $D c$ by $h D c-1$, rescaling the other numerators by $h$. The new integer score is
#num(30,$ h (h N(W) + N_1(W)- N(W)). $)
Each $N(W)<=-1$. It suffices to choose an integer $h>=2$ larger than every $N_1(W)-N(W)$. This is the argument used in the formal proof. Applying $cal(U)(a)$ to uniform weights gives $c_*<=a<c$.

== The deleted diagonal in the degree estimate

#thm[Lemma 9.][Suppose $cal(U)(a)$ holds. For every triangle-free orientation with probability weights $x$, some vertex $i$ satisfies $x(O_i)<=a(1-x_i)$.]

*Proof.* Otherwise there are fixed $G,x$ and $delta>0$ such that
$ x(O_i)>= a(1-x_i)+delta quad "for every" i. $
Take any other triangle-free orientation $H$ with probability weights $y$. Replace every vertex of $G$ by a copy of $H$ and put weight $x_i y_j$ at $(i,j)$. As for (20), the product has no directed triangle, and its outgoing mass at $(i,j)$ is
#num(31,$ x(O_i)+x_i y(O_j^H). $)

For any $d<=a$ such that $cal(U)(d)$ holds, some pair has (31) strictly less than $d$. Write $q=y(O_j^H)$. We get
$ d>delta+(1-x_i)a+x_i q >= delta+min(a,q). $
Since $d<=a$, we have $q<d-delta$. Thus $cal(U)(d-delta)$ holds. Starting from $d=a$ and iterating gives a nonpositive upper threshold, impossible even on a singleton. #endproof

#pagebreak()

*Conclusion of the proof of Theorem B.* Restrict to the positive support of the given weights and divide by $X$. Apply Lemma 9 with $a$ from Lemma 8. Restoring the original scaling yields a vertex of positive weight with
$ x(O_i)<=a(X-x_i)<=c(X-x_i). $
The last comparison is strict when there are at least two positive weights. For unit weights on $n>1$ vertices this gives $delta^+(G)<c(n-1)$, as asserted. #endproof

== Consequences for finite orders

Since the minimum outdegree is integral, the triangle conjecture at order $n$ follows whenever $ceil(n/3)>=c(n-1)$. More explicitly, write $n=3k+j$ with $j in {0,1,2}$. Solving this inequality gives the following ranges for $n>1$.

#align(center)[
#set text(size: 11pt)
#table(columns:(18mm,35mm,35mm,27mm,29mm),align:center,inset:(x:4pt,y:5.5pt),stroke:none,
table.hline(stroke:.55pt+deep),
[$j$],[Degree needed],[Condition],[Largest $k$],[Largest $n$],
table.hline(stroke:.4pt+fine),
[$0$],[$k$],[$(3c-1) k <= c$],[$25$],[$75$],
[$1$],[$k+1$],[$(3c-1) k <= 1$],[$76$],[$229$],
[$2$],[$k+1$],[$(3c-1) k <= 1-c$],[$50$],[$152$],
table.hline(stroke:.55pt+deep))
]

These are consequences of one uniform estimate. In particular the last column lists three different residue classes. It gives all orders through $77$. It makes no claim about the largest order that can be handled by separate searches or case arguments.

== What remains for the conjecture

The two constants in (3) measure different obstacles. An improvement in $K$ makes (24) stronger at every configuration on which the two fresh positions have a positive chance of being blank in the common set. The role of the mixed measures in Section 6 was to obtain such an improvement without needing the sharp value of $c_*$ as input.

There is also a constraint on possible stronger versions of Theorem A. In the circle example on $3r+1$ vertices, order the vertices cyclically. If the weights satisfy $x(O_i)=1$ for every $i$, subtracting consecutive equations shows $x_(i+1)=x_(i+r+1)$. Since $r$ and $3r+1$ are coprime, the weights are all $1/r$. They give $x^top U x=3+1/r$ and $x^top B x=3+4/r$. Thus even requiring equality of all outgoing masses permits energies tending to three. A proof of the endpoint by this route must allow arbitrarily small slack on these examples.

Neither the assertion $K=3$ nor the threshold $c_*=1/3$ follows from the two computations here. If $c_*=1/3$, independent blowups in the proportions of rational probability weights would give outgoing mass at most $1/3$ at some vertex. This extends to real weights by continuity of the minimum of finitely many linear forms. Lemma 9 would then apply for every $a>1/3$, yielding $delta^+(G)<n/3$.

#pagebreak()

= 11. Formal verification

The proof files use Lean 4.37.1 and mathlib. Graphs are relations on finite types, and all integrals over positions are finite sums. The real inequalities are proved for arbitrary nonnegative real weights. The finite inequalities use the natural numbers and the integers. We give some details on how the large computations enter the proof.

== The first certificate

In #raw("FiveHalves.lean") the multipliers of Lemma 2 are obtained by minimization and a derivative test. The formal argument keeps the degree bound as a parameter in this part. It instantiates it with #raw("Moments.Bootstrap.prior") when applying the mixed certificate. The proof of the last inequality in (20) uses weights $x_i$ at each copy, multiplying both sides by $m^2$.

The finite inequalities on mixed samples appear as #raw("Moments.Fifth.numerical"). They are evaluated with integer multipliers. The proof of nonnegativity after integration and the sign tests on words are separate. One may replace the table by another with the same verified properties without changing the argument about the minimum.

== Checking all relabelings

The six-position proof in #raw("SixTheory.lean") uses successive cyclic rotations of initial segments of lengths $2,3,4,5,6$. To see why these give the full symmetrization, start with length six. One rotation puts a chosen vertex last, and the earlier rotations put the remaining five in any prescribed order, by induction. The formal proof uses the invariance of the sum under each of these operations, and the preservation of admissibility.

Rank words by reading the digits in order of increasing larger endpoint, then increasing smaller endpoint, with the first digit most significant. Thus a strict decrease in the five-position prefix gives a strict decrease in the whole word. Suppose there is an admissible six-position word violating (28), and choose one of least rank. No permutation of its prefix can decrease the prefix rank, and no permutation of the whole word can decrease its rank.

The tables in #raw("SixPatterns.lean") use this consequence at two levels. For each admissible prefix they provide either a permutation giving strict decrease or an address of an equal word in a binary tree. At each listed prefix, inspect every final column and do the same for the whole word. In each case the comparison or the equality is checked. Thus a least violation must occur in the final tree. The sorting procedure used to produce the addresses need not be trusted. Completeness of the tree suffices, even without uniqueness.

The $6583$ leaves are divided among eight files #raw("Signs0.lean") through #raw("Signs7.lean"). Each sign is proved by reduction with #raw("decide +kernel"). The tree structure then combines these proofs with the coverage argument. There is no axiom for the output of an external computation.

#pagebreak()

== Integer matrix products

For speed the Lean certificate expands each match once as a set of ordered extensions. It can change the order of the roots within the active and inactive groups to place a witness at a fixed position. Such a permutation of a record preserves its symmetrized sum. It stores the integer rows for (27) and the corresponding Gram matrices. There are $47$ matrices. We explain how all their entries can be checked by a small number of large integer products.

Let $a_(i j)$ be the entry of one integer array, with at most $512$ rows and $n$ columns numbered from zero. Use the constants
$ L=2^96, quad B_0=2^42, quad M_0=2^95, quad R=sum_(j=0)^(n-1) L^j . $
Store each row as $t_i=sum_j (a_(i j)+B_0)L^j$. Verify that each of its first $n$ digits lies in $[0,2 B_0)$. Only these digits enter the result. A multiple of $L^n$ would have no effect on any entry that we read. For each column index $s$ the stored output row $u_s$ is checked against
#num(32,$ u_s = M_0 R + sum_i a_(i s) (t_i - B_0 R). $)
On expanding this equality the coefficient of $L^j$ is $M_0+sum_i a_(i s) a_(i j)$. The absolute value of the sum is at most $512 B_0^2=2^93$. Thus each coefficient lies in $[0,L)$, and the digit can be read with no carry from another position. Subtract $M_0$ to recover the Gram entry.

This computation is justified by #raw("Moments.Six.Wire.read"). The equalities (32) and the range conditions are checked in #raw("SixGrid.lean"). A second theorem identifies the score obtained by table lookups with the formula integrated in the proof. This distinction is useful because the score is evaluated on every permutation of every leaf.

== Endpoints of the formalization

The following names specify the main statements. The file #raw("Statements.lean") also gives versions using Boolean matrices, explicit sums and explicit distinctness conditions.

#block(inset:(left:6pt),[
#set text(size:11pt)
#table(columns:(81mm,71mm),inset:(x:3pt,y:4pt),stroke:none,
table.hline(stroke:.55pt+deep),
[#raw("Moments.Weighted.strict")],[Strict bound with diagonal],
[#raw("Moments.off_diagonal")],[Distinct ordered missing pairs],
[#raw("Moments.Six.uniform_bound")],[Uniform gap below #goal],
[#raw("Moments.Six.strict_weighted_bound")],[Strict form on the positive support],
[#raw("Moments.Six.triangle")],[Degree threshold in integer form],
[#raw("DirectDegree.finite_orders")],[The three finite ranges on page 19],
table.hline(stroke:.55pt+deep))
])

The formal proof includes the estimates with slack and the finite-order implications. The discussion of earlier literature, the search for coefficients and the examples explaining sharpness are outside the formalization.

#pagebreak()

= 12. Finding and checking the certificates

This section describes how to search for the numbers. The rational inequalities in the two data files suffice for verification. They are insensitive to how the coefficients were found.

== The mixed calculation

Use one representative per typed orbit on four positions, set the other records to zero, and take the multipliers in (14) as variables. For each typed orbit on four or five positions compute the linear form obtained by summing (15), or (16) and (17), over its orderings. Impose an upper bound of $-1$ at order four and zero at order five. Use the sign restrictions of Section 6 and drop the forbidden set coefficients. This is a linear feasibility problem. Clearing a common positive scale and testing nearby integers allows one to verify solutions without an assumed error bound on a linear programming solver.

There is no need to normalize by total vertex weight. Indeed, introducing $X$ as another unknown and normalizing the measures to probabilities would put unknown factors in the identities used to compare extensions. In the chosen coordinates both orders are tested directly. The only upper bound on a measure used in (14) is $H<=5/2$.

== The six-position calculation

We began with the last calculation of #ref(5). In a quadratic term write $alpha$ for the coefficient of the blank event in (25). A useful initial change when replacing $alpha$ by $lambda alpha$ is to multiply $r$ by $lambda$ and divide the linear weight or Gram matrix by $lambda$. This preserves the blank term and the term linear in $r$, and changes the constant term from $r^2$ to $lambda r^2$ per old unit of weight. Here $lambda<1$.

For a chosen threshold, the score of each orbit is linear in the linear weights and in the Gram entries. Retain the square factors as variables. A change $E$ to a factor $Q$ changes the matrix by
$ Q^top E + E^top Q + E^top E . $
This allows a least-squares step with linearized inequalities on orbits close to having nonnegative score, followed by a line search using the full quadratic expression. Allowing some initially zero multipliers to enter the step is useful. They can be selected by the signs of their coefficients in the dual combination of active constraints.

For the last steps we also used the dual combination to set the metric on changes to the factors. If that combination pairs a Gram block with a symmetric matrix $W$, the contribution quadratic in the change is $op("tr")(E W E^top)$. We penalize directions with large positive eigenvalues of $W$ more heavily, using a positive lower cutoff on the penalty. This can reduce the loss in a full step from the quadratic terms.

For any candidate used in the proof we round the coefficients and require a fresh integer sign test. An unsuccessful trial can be used to initialize a new search. No optimality assertion about this family of scores is needed.

#pagebreak()

= References

#block[
  #set text(size:11.4pt)
  #set par(leading:.69em,spacing:1.13em,hanging-indent:15pt,justify:false)

  #ref(1) L. Caccetta and R. Häggkvist. On minimal digraphs with given girth. _Congressus Numerantium_ *21* (1978), 181–187.

  #ref(2) A. A. Razborov. #link("https://doi.org/10.2178/JSL/1203350785")[Flag algebras.] _Journal of Symbolic Logic_ *72* (2007), 1239–1282.

  #ref(3) J. Hladký, D. Král’ and S. Norin. #link("https://arxiv.org/abs/0908.2791")[Counting flags in triangle-free digraphs.] _Combinatorica_ *37* (2017), 49–76.

  #ref(4) N. Umaru. #link("https://github.com/hhmm-umr/caccetta-haggkvist-triangle-bounds/tree/b6c3ac94aafaadfe1aec2898c916d9cb6597b32f")[Triangle bounds for the Caccetta–Häggkvist conjecture.] Public manuscript and code, 2026. See the six-position system and the exact certificates. #link("https://doi.org/10.5281/zenodo.24853002")[Zenodo archive.]

  #ref(5) P. Wu and Q. Peng. #link("https://github.com/zxcipo753/caccetta-haggkvist-farkas-bound-033793/blob/a5dce16ae724712e7fb01d1358c1cdc8ddffc559/main.tex")[Directed triangles at minimum outdegree $0.33793n$.] Preprint, 12 December 2026. See Lemma 2 for the missing-pair inequality and the last stage of the #link("https://github.com/zxcipo753/caccetta-haggkvist-farkas-bound-033793/blob/a5dce16ae724712e7fb01d1358c1cdc8ddffc559/verify.py")[certificate data.]

  #ref(6) T. Correia. #link("https://www.tomdco.com/research/caccetta-haggkvist-triangles-033837")[Directed triangles below $0.33837$, short directed cycles, and minimum-outdegree second neighborhoods.] Preprint, 16 December 2026. See the weighted missing-pair inequality.

  #ref(7) OpenAI. #link("https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026")[A proof of Seymour’s second-neighborhood conjecture.] Preprint, 23 September 2026. See Theorem 1.1 and Corollary 6.1.

  #ref(8) R. Bourneuf, P. Charbit, S. Coulomb and S. Thomassé. A short proof of Seymour’s Second Neighborhood Conjecture. #link("https://arxiv.org/abs/2611.32872")[arXiv:2611.32872] (2026).
]

#v(1em)
#rule
#mark[Data attribution.] The six-position files adapt data from #ref(4) and #ref(5) under the Apache License, Version 2.0. The accompanying notice identifies the revisions used and the modifications. The mixed four- and five-position certificate in Section 6 is a separate calculation.

#v(.45em)
#mark[Verification and authorship.] This preprint, the certificate searches, the verification programs and the formal proofs were prepared with OpenAI Codex. The manuscript has not been peer reviewed. The numerical comparison in Section 2 concerns the cited versions of the available manuscripts.
