# Small-prime admissibility filter for the Batch192 high-prime moment

This is an improvement to the prior **ordinary core-density plus distortion-sieve tail** reduction in EP273_Key63_Batch192_UA/README_UA.md, §§5.1–5.3. It is conditional on that analytic reduction, not a lower bound for the finite core.

When the largest prime factor q of a modulus exceeds the cut, write m=2*d*q^a, with a>=1 and P+(d)<q. The inherited k-th moment includes a sum over tuples (d_i,a_i), weighted by 1/[2*lcm(d_1,...,d_k)] and q^{-sum a_i}, including repeated tuple positions. For m+1 prime and q>2^r>13, write d=product_{p in P} p^{e_p} * d' with P={2,3,5,7,11}. The factor d'*q^a is a unit modulo 3*5*7*11. Consequently, for each tuple position and each odd ell in P, the vector e must avoid one nonzero target residue of product p^{e_p} modulo ell. The targets may vary between tuple positions and with the outside factors; the proof takes their maximum, not any unproved independence.

For a box A=(a_p), let n(A) be the maximum, over all target choices, of the number of exponent vectors 0<=e_p<=a_p satisfying the four modular exclusions. Therefore the number of admissible k-tuples in the box is at most n(A)^k, even when the target differs between positions. All grouped primes are <= initial cut, hence their distortion multiplier is 1. The elementary identity p^{-max e} = sum_{a>=max e}(1-1/p)p^{-a} turns the grouped moment into a sum over boxes. Its upper bound is

  sum_A n(A)^k product_p (1-1/p)p^{-a_p}.

The full unrestricted sum has product factors E(p,k)=sum_{a>=0}(1-1/p)p^{-a}(a+1)^k. Exact finite prefix-box sums are computed using cumulative tensors and integer Horner contraction; the omitted boxes are bounded by the difference between the unrestricted full sum and its exact prefix. Newton differences evaluate E(p,k) rationally. No box is omitted without charge.

Independent exact verification in filter_tail.py uses A=(17,11,8,7,5) and proves ratios strictly below 291/1000 (k=3) and 1/4 (k=4). It multiplies ONLY the prior high-prime moment cost by that ratio. The large-smooth-modulus charge is unchanged. Increasing the exact sieve base in the inherited rational prime envelope is valid because its derivation uses the corresponding base exponent h; all ranges above that base remain included.

At h=26, exact comparisons checked by filter_tail26.py certify:
- ordinary-tail charge for (r,b)=(32,640) less than 128/10^12 (about 1.277391108022e-10), more than 57 times smaller than the previous bound.
- charge for (r,b)=(29,493) strictly below 2^-27 (about 7.074698607532e-9).

Thus the earlier target D_core>2^-27 can use a smaller finite domain with P+(m)<=2^29 and m<=2^493, provided the inherited reduction and same ordinary measure are verified. It is still astronomically large and its lower density is unproved. No whole key or mask closure follows by itself. These ordinary-density tail estimates must not be combined numerically with capped or differently normalized Source227 measures without a separate bridge.

## Extra filter at 13, and sharper large-smooth charge

When the all-position exponents at 13 have s zero entries, the positions with zero must avoid a prescribed nonzero target modulo 13, while the positive positions automatically pass the admissible-successor test at 13. Let n0(A)=n(A) and n1(A) be the maximum count when the box vector also avoids a target mod13. Then the tuple count is bounded by n0(A)^(k-s)*n1(A)^s. For the 13-coordinate, the weighted maximum over the k-s positive exponent positions is exactly E(13,k-s)/13 (shift by one), or 1 if s=k. Sum over s with binomial(k,s); omitted boxes again receive the unrestricted bound. Exact tensor script filter13.py proves ratios <0.264 for k=3 and <0.213 for k=4.

For the smooth oversized tail, every allowed modulus is even, so the geometric factor at 2 is x/(1-x) with x=2^(5/r-1). For primes in (2^j,2^(j+1)], use the exact sieved count when j<h and the inherited central-binomial bound otherwise. Since exponent 5/r-1<0, each p^(5/r-1)<=2^(j*(5/r-1)); then -log(1-z)<=z/(1-z). Use the inherited rational ceiling of powers of two. The independent final_tail.py checker proves the resulting total tail charge:
 - r=28,b=359: <2^-27 (approximately 7.395335068164e-9);
 - r=29,b=354: <2^-27;
 - r=32,b=640: <116/10^12, over 63-fold below the previous numerical bound.

Thus the earlier finite-core target can use (P+(m)<=2^28, m<=2^359) at the same 2^-27 density threshold. This is a strict reduction under the previous analytic assumptions, not a proof of positive core density.
