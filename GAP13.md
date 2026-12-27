# Thirteen selected smooth moduli outside the divisors of 5040

This page records conditional deductions through the 2,938-row supplement. Its input estimates concern a normalized representative of a hypothetical cover. In particular the number 13 here counts selected moduli, not distinct prime factors.

Let $E$ be the set of selected 7-smooth moduli which do not divide 5040. For $F\subseteq E$ let $R(F)$ be the density covered by the classes in $F$ and by no other selected 7-smooth class.

## External inputs

The supplement reports the following conclusions, assuming the earlier normalization, loss comparison and tree calculations.

* Each open row requires $|E|\ge13$. In increasing order its members at ranks 10 through 13 are at most 24,696, 44,100, 121,500 and 163,840 respectively.
* For $J\subseteq E$ with $|J|\le12$, one has $10^{12}R(E\setminus J)>341949738$.
* For 2,944 rows the reported minimum is already at least 14. In the remaining 44 rows, if $|E|=13$, the [initial list](exact13.tsv) contains 244 pairs of row and possible mask. The low to high bits stand for 96, 100, 108, 150, 162 and 192. The first bit is set and at least three of the other five bits are set in each remaining mask.
* If $|E|=13$, the reported bounds on ranks 10 through 13 are 2,016, 2,592, 2,800 and 2,916. Feasibility of a surviving mask is unknown.

For the 3,000-row input, [Turn.lean](Turn.lean) checks the comparison giving upper bounds 0.159323513944 above 7 and 0.040506705566 from 107 onwards. The second amount is included in the first. The 2,988-row input adds credits of $(4542371586192+482337125552)/2^{55}$. The second numerator already includes the Turn107 improvement. The resulting upper bounds before the geometric adjustment are 0.159184050262 and 0.040367241883. [Gap13.lean](Gap13.lean) checks the rational arithmetic. The validity and disjointness of the credited amounts are external.

## Formal implications

Suppose $|E|=13$. For any $m\in E$ take $J=E\setminus\{m\}$. Then $R(\{m\})\le 1/m$, so $341949738m<10^{12}$. This gives $m\le2924$. For $2917\le m\le2924$ a proper divisor of $m+1$ is, in order, $2,3,2,23,2,37,2,3$. Thus $m\le2916$ without another smoothness test.

If a different selected smooth class modulo $n$ meets the one modulo $m$, it removes $1/\operatorname{lcm}(m,n)$ from the available density. At $m=2916$ the quantity $\operatorname{lcm}(m,n)/m$ must exceed 347. This forbids every $n\le347$ and every divisor of 5040, since $5040/\gcd(5040,2916)=140$. At $m=2800$ the ratio must exceed 23, which also forbids every divisor of 5040. These statements are proved in [Gap13.lean](Gap13.lean) from the exclusive density hypothesis.

## Updated exclusive density

The 2,973-row supplement adds $3245028620141/2^{55}$ to the previous credit. The new upper bounds are $0.159093982624$ and $0.040277174246$ before the geometric adjustment. Subtracting $6755399442/2^{48}$ gives upper bounds $0.159069982624$ and $0.040253174246$. The reported bounds for ranks 10 to 13 of $E$ are now 23040, 40960, 96000 and 137200. If $|E|=13$, the respective reported bounds are 1800, 2160, 2250 and 2268.

In the latter case take the updated external estimate $10^{12}R(\{m\})>432017376$ for each $m\in E$. It gives $m\le2314$. For each larger candidate than 2268 through 2314, [Gap2268.lean](Gap2268.lean) certifies a proper factor of the successor or a prime divisor greater than 7 in the modulus. More generally if $n\mid mk$ and the two classes meet, then
$$
432017376/10^{12}<1/m-1/(mk).
$$
For $m=2268$ this forbids $k\le49$. This includes every $n\le49$ and every divisor of 5040 since $5040\mid2268\cdot20$. The estimate is required only for the chosen $m$.

## The 2,946-row supplement

The two additional credits sum to $(1587349314411+212852666049)/2^{55}$. The new upper bounds are 0.159044016982 and 0.040227208604 before the geometric deduction. The external window calculation bounds the first thirteen elements of $E$ by 378, 490, 672, 882, 1470, 3000, 4860, 7350, 11250, 22500, 37632, 86016 and 121500 in order.

For $|E|=13$, use the updated input $10^{12}R(\{m\})>481983018$. This implies $m\le2074$. For the 58 integers from 2017 through 2074, [Gap2016.lean](Gap2016.lean) checks a proper factor of the successor or a prime above 7 in the modulus. Thus $m\le2016$. At 2016 the intersection test now forbids all $k\le35$, including every divisor of 5040 as $5040\mid2016\cdot5$.

## Overlaps after projection

Fix the current period $Q$. For class $i$ put $g_i=\gcd(Q,m_i)$. Over each live cell modulo $Q$ in its projected phase, the fraction hit is exactly $g_i/m_i$. For two labels put $G=\operatorname{lcm}(g_i,g_j)$ and $M=\operatorname{lcm}(m_i,m_j)$. When $\gcd(m_i,m_j)=\gcd(g_i,g_j)$ and $G=\gcd(Q,M)$, every cell in the intersection of the projected phases has simultaneous hit fraction $G/M$. Indeed the first equality gives compatibility of the original phases. The second gives compatibility with the cell. [Lifting.lean](Lifting.lean) proves both exact counts by an injection on a single orbit and repetition over the enlarged period.

Take any collection of edges in which each label has at most one smaller parent. Each selected intersection may be subtracted in full from the sum of the selected hit weights. At a point with $k>0$ hits, the smallest label hitting it contributes no edge, leaving at most $k-1$ deductions. [Forest.lean](Forest.lean) proves this for arbitrary nonnegative integer weights. It also allows the union of any number of earlier hits to be deducted once per label. Rational weights follow by clearing denominators.

## Additional search

**Conditional result.** Of the 244 pairs for $|E|=13$, another 123 have successful trees with 227,980 vertices. The [remaining list](survivors13.tsv) contains 121 pairs in twelve rows of 121212. This forces at least 14 members of $E$ in 32 of the 44 rows, including all five formerly unresolved rows of 122112. It leaves the larger sizes open. Intersecting with the [94 pairs](supplement13.tsv) from the newer supplement leaves 89 pairs in the same twelve rows. The additional exclusions at size 13 use only the older loss bound.

Fix a pair from the original list. Put $Q=907200$ and $T=10^{12}$. Include every mandatory as yet unassigned label and restrict the optional labels above 192 to the supplement's candidate list for this pair. This step uses the external guarantee that each member of a solution is individually available. If $k$ of the six small labels are selected, exactly $13-k$ optional labels must be selected. Thus dummy entries may have price zero. The single-hit coefficient for a label $m$ is rounded up to $\lceil T\gcd(Q,m)/m\rceil$.

For one choice of weights let $b_i$ be the highest projected charge of label $i$. The baseline takes the largest $13-k$ optional charges, with $p$ the first unused charge. Ignoring labels with $b_i\le p$ is safe in the deduction below. For $b_i>p$ a selected label pays the deficit from its own maximum, while an omitted one pays $b_i-p$. Indeed the baseline for the optional labels is $(13-k)p+\sum_i(b_i-p)_+$. Subtracting the actual charges gives at least those deficits. Mandatory labels pay the deficit from their own maximum and cannot be omitted.

Join a child only to a smaller actual modulus, using the compatibility tests above. For a pair of selected phases debit every common live cell with the coefficient $\lfloor TG/M\rfloor$, with its weight. The resulting sum of deficits and intersections is a valid deduction by the forest inequality. Minimize it from leaves to roots. Subtract the minimum current cost of a child from every one of its entries, add this minimum to the guaranteed deduction and send the parent the minimum residual cost plus edge cost for each parent state. The parent choice can be made greedily because every resulting forest gives a lower bound. A vertex may be omitted entirely for speed. Capping costs at $32000T$ is safe if omitted high-cost states are still represented by that cap. Here each message minimum starts at the cap, even when the explicit state list is empty.

[The generator](quota13.py) extends the external solver with the projected forest, exact candidate lists and zero dummy charges. The test uses threshold $159185/10^6$ before the geometric deduction. All successful trees were also replayed within their batches in reverse order at a cap of 180,000 vertices. Each recorded line has success flag 1 and one more vertex than edge. A failed search contributes nothing.

~~~sh
python3 ledger.py
bash quota13.sh /path/to/EP273_19_3071_20261227.zip /path/to/EP273_19_2988_20261227.zip
~~~

The first command checks the partition, forced bits and counts. The second requires the two external archives at the hashes in [the script](quota13.sh). It rebuilds the pinned solver inputs and compares the output against [the records](trees13.tsv). The counts and projection lemmas in this repository do not certify the external normalization, candidates, loss model or search traversal in Lean.

The supplement's 94 pairs are an external input. The file matches exact13.tsv in EP273_19_2946_20261227.zip (SHA-256 eb70e91d14912fee929a3167932ec3909c203b89b796486b7d684fa428fb4395). The separate whole-row comparison uses EP273_19_Pairs107_20261227.zip (SHA-256 d6b9b6d2715619a5a27dae6099bcf148cd3cd0770bae9bb96d10d8a71d021cd4).

## A simultaneous test for every retained subset

Take the 89 pairs obtained by intersecting the 121 surviving pairs with the 94 pairs of the 2,946-row supplement. Suppose $|E|=13$. At a search node use the branch order for assigned members of $E$ and place unassigned members afterwards. Let $A$ exclude the fixed smooth classes outside $E$. Give each member a capacity equal to its mass in $A$ after removing the earlier assigned hits. This only uses the assigned classes preceding that member.

For any $J\subseteq E$, every point counted by $R(E\setminus J)$ has a first hit in $E$ and this hit belongs to $E\setminus J$. The sum of the capacities outside $J$ therefore dominates that density for **all** choices of $J$ simultaneously. [Exclusive.lean](Exclusive.lean) proves this with arbitrary nonnegative integer weights and any subset of the preceding hits removed.

Use the external strict bounds $10^{12}R(E\setminus J)>D_j$ for $j=|J|$ from columns D0 through D12 of lifted.tsv. Bound each assigned capacity by the live count removed when it was selected. For each unassigned compulsory label use the maximum projected mass in any phase. For the optional labels use the largest available maxima up to the required quota. Each such label must still meet the single-member bound of patterns13.tsv. Sorting these thirteen upper estimates in decreasing order gives coordinatewise upper estimates on the sorted capacities. Every suffix after the first $j$ entries must sum to more than $D_j$ in the same units. Otherwise retain the $j$ largest actual capacities to obtain a contradiction. The phase tests in the projected forest use the same necessary single-member bounds.

At threshold $159045/10^6$ this gives [34 further exclusions](debits13.tsv), with 57,510 vertices. The 34 successes were replayed in reverse order within two batches. The 55 remaining pairs still involve 12 rows, all in 121212. There is no conclusion for larger $E$ from this test. To list the pairs run `python3 ledger.py`. To reproduce the search with the two pinned external archives run

~~~sh
bash exclusive13.sh /path/to/EP273_19_3071_20261227.zip /path/to/EP273_19_2946_20261227.zip
~~~

## The 2,938-row supplement

The combined extra deduction is $(169659320407+5999137519+1709645804+25194739341)/2^{55}$. The first term includes the Marked107 contribution once. The new external bounds before geometry are $0.159038394734$ and $0.040221586355$. [AfterMarked.lean](AfterMarked.lean) checks the arithmetic with the earlier prices. The exact-size list of 94 pairs is unchanged. At $|E|=13$ the new input $10^{12}R(\{m\})>487605266$ implies that a class modulo 2016 cannot meet one modulo $n$ when $n/\gcd(2016,n)\le58$, by the same intersection argument. The archive EP273_19_2938_20261227.zip has SHA-256 292b6077196d89bb244dc90fa5e07f7d2b94bef5672529cb3ce35e6990c66fbf.
