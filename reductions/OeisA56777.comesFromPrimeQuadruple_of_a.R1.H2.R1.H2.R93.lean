import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1
import Mathlib.Data.Nat.Prime.Factorial
/-
A056777: excludes all small ordered-prime gaps, with a thin hyperbola window.
For d=p-r and k the squarefree cofactor support count, the odd
root of r^4+4*r^2+7*r+6 modulo each 2^j is unique: the difference
quotient at two odd inputs is odd. Root bounds give r>=340k and
confine d<60k to d<2040.
For all 339 nonzero multiples of six below 2040, exact factors and
kernel-checked Lucas/Pratt certificates reduce the candidates satisfying
the dyadic and residue conditions to 20; 16 have composite r,
and the remaining four contradict q>p, q congruent to 2 mod 3,
or the necessary lower-hyperbola condition. Thus d>=2040 and
d>=60k in the entire ordered two-square sector. Combining the unique dyadic root with r ≡ 2 mod 3 gives
a unique CRT root modulo 3*2^k. If d<240k the cubic bound forces
even 10<=k<=38. For every allowed d, the quotient e=G/p is
computed after removing gcd(G,256!), coprime to p. The reduced
quotient residue modulo 3*2^k is checked exactly. All
in-range positive quotients either fail divisibility or yield
r<4096 or a multiple of eleven. Thus d>=240k. The cubic-corrected
Cauchy inequality now gives 36A^2<(dq)^2 for A=pq-r(p+q-1)
and the strict six-fifths hyperbola window.
New: fixed positive quotient B gives finite height for both repeated
primes and r (p<2B³, q<4B⁵), with B<d<6B, B>750 and B>40k.
No oracle or native_decide. Other sectors open.
Credit @eruannaarte #400643 for earlier shape and weaker gap.
-/
/-
A056777: exact cubic-corrected cofactor deficit and repeated-prime gap.
The full integer product loss is retained after removing the two
squared lower primes. With X=(p³-1)(q³-1), Y=p³+q³-1, P=p³q³,
r³ X(m²-phi(m)sigma(m))+r³Y m²=P m²+E, 0≤E<m².
Thus r³Y≤P and exact Cauchy gives the sharper gap
r³ X A² < k(P-r³Y+1)(r(p-1)(q-1))², A=pq-r(p+q-1).
In particular r³(m-phi(m))² < k m² and 7p<16r.
The Cauchy method and earlier weaker gap are credited to
@eruannaarte #400643; our new constraint retains the exact cubic
contributions of both repeated primes and the integral error.
The exact normalized phi-sigma product loss bounds the entire
squarefree reciprocal-square sum via a product inequality. Cauchy
then proves r³(m-phi(m))² ≤ 3 k m², k = number of cofactor primes.
The dyadic primitive carrier forces 80k ≤ r throughout r ≥ 4096.
Consequently 2p < 5r for the smaller repeated lower prime p.
The exact determinant A=pq-r(p+q-1) satisfies
r³ A² ≤ 3k (r(p-1)(q-1))², a quantitative bound without a cap on q.
Prior reductions of the ordered two-square sector are rederived.
This strengthens an infinite sector; universal proof remains open.
Credit @para1lel #356218 for related Cauchy methods in a different
H1 repeated-prime sector, and @eruannaarte #400643 for overlap in shape.
Source OEIS A056777.
-/
/-
A056777: exact normalized phi-sigma product loss and sparse carrier.
For the ordered two-square large-base sector, the integer identity
r³ φ(u)σ(u)+u²+4(r³+2r²+3r+3)u+F(r)C(r)=r³u² holds.
Every squarefree cofactor prime t satisfies t²≥r³ by exact integral
cancellation. No product of three cofactor primes, counted with
multiplicity, can divide the sigma carrier. In particular a squared
cofactor prime in the carrier excludes any other cofactor prime there.
The earlier shape and graph lemmas are rederived as prerequisites.
This is a new restriction on an infinite sector, not a full solution.
-/
/-
A056777: exact cyclic radical and sparse successor-divisibility graph.
In the ordered two-square sector all lower prime factors exceed r (known overlapping shape constraint, credit @eruannaarte #400643).
The normalized totient moment forces the lower squarefree radical coprime to its totient, so no predecessor-divisibility edges exist;
gcd(u,phi(u))=p*q. The sigma moment determines gcd(u,sigma(u)) exactly as gcd(m,C) for the fixed sigma carrier C.
An integral Bezout identity bounds gcd of the two carriers by 348.
At most three cofactor primes divide sigma(u), hence at most three vertices source successor edges.
If t has at least two sigma factors, the carrier valuation at t is exactly one and its normalized unit restricts u/t.
This is a structural reduction of an infinite sector; both residual hypotheses remain open.
-/
/-
A056777: residue-eight support populations and exact dyadic unit balance.
The full ordered sector has m ≡ 5 mod 8. Population counts force
A+C ≥ k+1; equal cross-term valuations consume an extra bit and
require 2g ≥ 3k+vp+vq+2. The first three excess depths force an
explicit large gap, hence congruences of the normalized odd units
modulo powers growing with the entire support size. The primitive
squared-carrier pair divided by 4^k has exact residues 1,4,0 and 5
modulo eight at the three excess regimes. Prior lemmas are retained
as prerequisites; the full conjecture is not resolved.
-/
/-
A056777: exact low-excess two-adic classification in the large ordered
two-square sector. Counts of cofactor primes congruent to 1 and 3 modulo
four are both even. The normalized cross identity classifies exactly the
first three possible quartic valuation depths and bounds the smaller
sign population at every higher depth. Earlier reductions are rederived
as prerequisites, not novelty claims. Both hypotheses remain open.
-/
/-
A056777: exact normalized cross-moment valuations in the ordered two-square
sector. The earlier linear and reflected moment reductions are retained.
Eliminating the common product gives the fixed quartic cross carrier; mixed
predecessor/successor supports have a common divisibility budget, and the
three distinguished prime factors impose forbidden congruences. The odd
dyadic root is unique at each depth. Earlier shape and dyadic cap results
are rederived; no full proof or global novelty claim is made.
-/
/-
A056777: signed successor-side moments in every nonempty cofactor
complement, with both parity gaps positive and exact normalized
first and cross terms. This is the reflection of the earlier
predecessor-side linear, cubic and primitive-carrier constraints,
which are rederived as prerequisites. Credit @para1lel #355576
and @eruannaarte #400643 for overlapping shape reductions.
The full conjecture remains open. Source https://oeis.org/A056777
-/
open scoped BigOperators ArithmeticFunction.sigma
open ArithmeticFunction
namespace Pair78
private def carrier152 (r:ℕ):ℕ:=r^2*(r-1)+6*r+6

private def sigmaCarrier154 (r:ℕ):ℕ:=r^4+r^3+3*r^2+6*r+6
private def beta154 (r p q:ℕ):ℕ:=r*(p-1)*(q-1)
private def gamma154 (r p q:ℕ):ℕ:=r^2*((p^2+p+1)*(q^2+q+1))

/-- The two normalized cofactor moments, in exact natural-number form. -/
theorem moments154 {u r s p q m B:ℕ} (hr:r.Prime) (hs:s.Prime) (hrs:r≠s)
    (hp:p.Prime) (hq:q.Prime) (hpq:p≠q)
    (hcp:p.Coprime m) (hcq:q.Coprime m)
    (hU:u=p^2*q^2*m) (hab:u+6=r^2*s)
    (hphi:(u+6).totient=u.totient+12) (hsig:σ 1 (u+6)=σ 1 u+4)
    (hBM:B*(p*q)=carrier152 r):
    (r-1)*(p*q)*m=beta154 r p q*m.totient+B ∧
    gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r := by
  let W:=p*q
  have hW:0<W:=Nat.mul_pos hp.pos hq.pos
  have hPQ:Nat.Coprime (p^2) (q^2):=(((Nat.coprime_primes hp hq).mpr hpq).pow_left 2).pow_right 2
  have hCM:Nat.Coprime (p^2*q^2) m:=Nat.Coprime.mul_left (hcp.pow_left _) (hcq.pow_left _)
  have hPh:u.totient=W*(p-1)*(q-1)*m.totient:=by
    rw[hU,Nat.totient_mul hCM,Nat.totient_mul hPQ,
      Nat.totient_prime_pow hp (by decide:0<2),Nat.totient_prime_pow hq (by decide:0<2)]
    dsimp[W];ring
  have hUW:u=W^2*m:=by rw[hU];dsimp[W];ring
  have hPhiN:u.totient+12=r*(r-1)*(s-1):=by
    rw[←hphi,hab,Nat.totient_mul (((Nat.coprime_primes hr hs).mpr hrs).pow_left _),
       Nat.totient_prime_pow hr (by decide:0<2),Nat.totient_prime hs,pow_one]
  have hUZ:(u:ℤ)+6=(r:ℤ)^2*s:=by exact_mod_cast hab
  have hPhi:(u.totient:ℤ)+12=(r:ℤ)*((r:ℤ)-1)*((s:ℤ)-1):=by
    zify[hr.one_le,hs.one_le] at hPhiN
    exact hPhiN
  have hId:r*u.totient+carrier152 r=(r-1)*u:=by
    have hUZ':(u:ℤ)=(r:ℤ)^2*s-6:=by omega
    have hPhi':(u.totient:ℤ)=(r:ℤ)*((r:ℤ)-1)*((s:ℤ)-1)-12:=by omega
    dsimp[carrier152]
    zify[hr.one_le]
    rw[hUZ',hPhi']
    ring
  have hEq:(r-1)*W*m=beta154 r p q*m.totient+B:=by
    rw[hPh,hUW,←hBM] at hId
    apply Nat.eq_of_mul_eq_mul_left hW
    unfold beta154
    change r*(W*(p-1)*(q-1)*m.totient)+B*W=(r-1)*(W^2*m) at hId
    nlinarith only[hId]
  have hS0 (t:ℕ)(ht:t.Prime):σ 1 (t^2)=t^2+t+1:=by
    rw[sigma_one_apply_prime_pow ht]
    norm_num[Finset.sum_range_succ,pow_succ]
    ring
  have hS1 (t:ℕ)(ht:t.Prime):σ 1 t=t+1:=by
    simpa[Finset.sum_range_succ,add_comm] using (sigma_one_apply_prime_pow (i:=1) ht)
  let G:=(p^2+p+1)*(q^2+q+1)
  have hSR:σ 1 u=G*σ 1 m:=by
    rw[hU,isMultiplicative_sigma.map_mul_of_coprime hCM,isMultiplicative_sigma.map_mul_of_coprime hPQ,hS0 p hp,hS0 q hq]
  have hSigN:σ 1 u+4=(r^2+r+1)*(s+1):=by
    rw[←hsig,hab,isMultiplicative_sigma.map_mul_of_coprime (((Nat.coprime_primes hr hs).mpr hrs).pow_left _),hS0 r hr,hS1 s hs]
  have hSig:(σ 1 u:ℤ)+4=((r:ℤ)^2+r+1)*((s:ℤ)+1):=by exact_mod_cast hSigN
  have hIdS:(r:ℤ)^2*(σ 1 u:ℤ)=((r:ℤ)^2+r+1)*u+((r:ℤ)^4+(r:ℤ)^3+3*(r:ℤ)^2+6*r+6):=by
    linear_combination (r:ℤ)^2*hSig-((r:ℤ)^2+r+1)*hUZ
  have hIdN:r^2*σ 1 u=(r^2+r+1)*u+sigmaCarrier154 r:=by
    unfold sigmaCarrier154
    exact_mod_cast hIdS
  have hEqS:gamma154 r p q*σ 1 m=(r^2+r+1)*W^2*m+sigmaCarrier154 r:=by
    rw[hSR,hUW] at hIdN
    unfold gamma154
    change r^2*G*σ 1 m=(r^2+r+1)*W^2*m+sigmaCarrier154 r
    nlinarith only[hIdN]
  exact ⟨hEq,hEqS⟩


private theorem squarefree_moments154 {m:ℕ} (hm:m≠0)
    (he:∀ t∈m.primeFactors,m.factorization t=1):
    m.totient=(∏ t∈m.primeFactors,(t-1)) ∧
    σ 1 m=(∏ t∈m.primeFactors,(t+1)) := by
  constructor
  · rw[Nat.totient_eq_prod_factorization hm,Nat.prod_factorization_eq_prod_primeFactors]
    refine Finset.prod_congr rfl ?_
    intro t ht
    rw[he t ht];simp
  · rw[sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
    refine Finset.prod_congr rfl ?_
    intro t ht
    rw[he t ht]
    simp[Finset.sum_range_succ,add_comm]


private theorem product156 {m:ℕ} (hm:m ≠ 0)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1):
    (∏ t ∈ m.primeFactors,t)=m := by
  have H:=Nat.prod_factorization_pow_eq_self hm
  rw[Nat.prod_factorization_eq_prod_primeFactors] at H
  calc
    (∏ t ∈ m.primeFactors,t)=∏ t ∈ m.primeFactors,t^m.factorization t:=by
      apply Finset.prod_congr rfl
      intro t ht
      rw[he t ht,pow_one]
    _=m:=H


private theorem sigmaCarrier_bound156 {r:ℕ} (hR:4096 ≤ r):
    0 < sigmaCarrier154 r ∧ sigmaCarrier154 r < 2*r^4 := by
  unfold sigmaCarrier154
  constructor
  · omega
  · have R1:4096*r ≤ r^2:=by simpa [pow_two] using (Nat.mul_le_mul_right r hR)
    have R2:4096*r^2 ≤ r^3:=by
      have H:=Nat.mul_le_mul_right (r^2) hR
      nlinarith only[H]
    have R3:4096*r^3 ≤ r^4:=by
      have H:=Nat.mul_le_mul_right (r^3) hR
      nlinarith only[H]
    nlinarith only[R1,R2,R3,hR]


private theorem cofactor_card156 {u p q m:ℕ} (hp:0 < p) (hq:0 < q) (hm:m ≠ 0)
    (hU:u=p^2*q^2*m)
    (hc:3 ≤ (u.primeFactors.filter fun t=>Odd (u.factorization t)).card):
    3 ≤ m.primeFactors.card := by
  apply hc.trans
  apply Finset.card_le_card
  intro t ht
  have H:Odd (u.factorization t):=(Finset.mem_filter.mp ht).2
  by_contra h
  have h0:m.factorization t=0:=by
    apply Finsupp.notMem_support_iff.mp
    simpa only[Nat.support_factorization] using h
  rw[hU,Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hp.ne') (pow_ne_zero _ hq.ne')) hm,
    Nat.factorization_mul (pow_ne_zero _ hp.ne') (pow_ne_zero _ hq.ne'),
    Nat.factorization_pow,Nat.factorization_pow] at H
  simp only[Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,h0,Nat.add_zero] at H
  rcases H with ⟨z,hz⟩
  omega


private theorem cofactor_size158 {m:ℕ} (hm:m ≠ 0)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1) (hk:3 ≤ m.primeFactors.card):
    8 ≤ m := by
  have H:2^m.primeFactors.card ≤ ∏ t ∈ m.primeFactors,t:=
    Finset.pow_card_le_prod _ _ _ (fun t ht=>(Nat.prime_of_mem_primeFactors ht).two_le)
  rw[product156 hm he] at H
  exact ((Nat.pow_le_pow_right (by decide:0  <  2) hk).trans H)


private theorem carrier_bound158 {r:ℕ} (hR:4096 ≤ r):
    0  <  carrier152 r ∧ carrier152 r  <  r^3 := by
  unfold carrier152
  constructor
  · omega
  · have H:4096*r ≤ r^2:=by
      have E:=Nat.mul_le_mul_right r hR
      nlinarith only[E]
    zify[show 1 ≤ r by omega] at *
    nlinarith only[H,hR]

/-- Recover W|A and the exact positive quotient from the original
two-square shape, without a near-gap assumption. -/
theorem broad_carrier158 {u r s p q m:ℕ} (hr:r.Prime) (hs:s.Prime) (hrs:r ≠ s)
    (hR:4096 ≤ r) (hp:p.Prime) (hq:q.Prime) (hrp:r  <  p) (hpq:p  <  q)
    (hm:1  <  m) (hcp:p.Coprime m) (hcq:q.Coprime m)
    (hU:u=p^2*q^2*m) (hab:u+6=r^2*s) (hphi:(u+6).totient=u.totient+12)
    (hsig:σ 1 (u+6)=σ 1 u+4):
    ∃ B:ℕ,0  <  B ∧ B  <  r ∧ B*(p*q)=carrier152 r ∧ r*(p+q-1)  <  p*q ∧
      (r-1)*(p*q)*m=beta154 r p q*m.totient+B ∧
      gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r := by
  let W:=p*q
  have hW:0  <  W:=Nat.mul_pos hp.pos hq.pos
  have hW2:r^2  <  W:=by
    have I:=Nat.mul_lt_mul_of_pos_right hrp hr.pos
    have J:=Nat.mul_le_mul_left p (show r ≤ q by omega)
    dsimp[W];nlinarith only[I,J]
  have hUW:u=W^2*m:=by rw[hU];dsimp[W];ring
  have hPQ:Nat.Coprime (p^2) (q^2):=(((Nat.coprime_primes hp hq).mpr hpq.ne).pow_left 2).pow_right 2
  have hCM:Nat.Coprime (p^2*q^2) m:=Nat.Coprime.mul_left (hcp.pow_left _) (hcq.pow_left _)
  have hPh:u.totient=W*(p-1)*(q-1)*m.totient:=by
    rw[hU,Nat.totient_mul hCM,Nat.totient_mul hPQ,
      Nat.totient_prime_pow hp (by decide:0  <  2),Nat.totient_prime_pow hq (by decide:0  <  2)]
    dsimp[W];ring
  have hPhiN:u.totient+12=r*(r-1)*(s-1):=by
    rw[←hphi,hab,Nat.totient_mul (((Nat.coprime_primes hr hs).mpr hrs).pow_left _),
       Nat.totient_prime_pow hr (by decide:0  <  2),Nat.totient_prime hs,pow_one]
  have hUZ:(u:ℤ)+6=(r:ℤ)^2*s:=by exact_mod_cast hab
  have hPhi:(u.totient:ℤ)+12=(r:ℤ)*((r:ℤ)-1)*((s:ℤ)-1):=by
    zify[hr.one_le,hs.one_le] at hPhiN
    exact hPhiN
  have hId:r*u.totient+carrier152 r=(r-1)*u:=by
    have hUZ':(u:ℤ)=(r:ℤ)^2*s-6:=by omega
    have hPhi':(u.totient:ℤ)=(r:ℤ)*((r:ℤ)-1)*((s:ℤ)-1)-12:=by omega
    dsimp[carrier152]
    zify[hr.one_le]
    rw[hUZ',hPhi']
    ring
  have hDU:W ∣ (r-1)*u:=by
    rw[hUW,pow_two]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hDP:W ∣ r*u.totient:=by rw[hPh];exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  have hDiv:W ∣ carrier152 r:=by
    have J:=Nat.dvd_sub hDU hDP
    rw[←hId,Nat.add_sub_cancel_left] at J
    exact J
  let B:=carrier152 r / W
  have hBM:B*W=carrier152 r:=Nat.div_mul_cancel hDiv
  have hCar:=carrier_bound158 hR
  have hB:0  <  B:=Nat.pos_of_ne_zero (fun h=>by
    rw[h,zero_mul] at hBM
    exact (Nat.ne_of_gt hCar.1) hBM.symm)
  have hBr:B  <  r:=by
    by_contra! h
    have J:=Nat.mul_le_mul h hW2.le
    nlinarith only[J,hBM,hCar.2]
  obtain ⟨hP,hS⟩:=moments154 hr hs hrs hp hq hpq.ne hcp hcq hU hab hphi hsig hBM
  let A:=(r-1)*W
  let beta:=beta154 r p q
  have hBeta:r ≤ beta:=by
    have J:1 ≤ (p-1)*(q-1):=Nat.mul_pos (by have:=hp.two_le;omega) (by have:=hq.two_le;omega)
    have I:=Nat.mul_le_mul_left r J
    dsimp[beta,beta154]
    nlinarith only[I]
  have hAp: A  <  beta:=by
    have hT:=Nat.totient_lt m hm
    have I:=Nat.mul_le_mul_left beta (show m.totient+1 ≤ m by omega)
    change A*m=beta*m.totient+B at hP
    have J:A*m  <  beta*m:=by nlinarith only[I,hP,hBeta,hBr]
    exact Nat.lt_of_mul_lt_mul_right J
  have hBetaId:beta+r*(p+q-1)=r*W:=by
    dsimp[beta,beta154,W]
    zify[hp.one_le,hq.one_le,show 1 ≤ p+q by have:=hp.one_le;omega]
    ring
  have hAid:A+W=r*W:=by dsimp[A];zify[hr.one_le];ring
  have hSlope:r*(p+q-1)  <  W:=by omega
  exact ⟨B,hB,hBr,hBM,hSlope,hP,hS⟩

private def pProd174 (S:Finset ℕ):ℕ:=∏ t∈S,t
private def pMinus174 (S:Finset ℕ):ℕ:=∏ t∈S,(t-1)
private def pPlus174 (S:Finset ℕ):ℕ:=∏ t∈S,(t+1)

/-- Count the factors that have exactly the selected ternary depth. -/
private def ternaryCount178 (b:ℕ)(S:Finset ℕ):ℕ:=
    ∑ t∈S,if 3∣(t-1)/b then 0 else 1

private theorem ternary_single178 (b t:ℕ)(hb:0 < b)(h3:3∣b)(ht:2 ≤ t)(hDiv:b∣t-1):
    t≡1 [MOD 3] ∧ (t+1)^2≡4*t+b^2*(if 3∣(t-1)/b then 0 else 1) [MOD 3*b^2] := by
  let z:=(t-1)/b
  let e:=if 3∣z then 0 else 1
  have hZ:z*b=t-1:=Nat.div_mul_cancel hDiv
  have hT:t=b*z+1:=by
    have H:=Nat.sub_add_cancel (show 1 ≤ t by omega)
    nlinarith only[hZ,H]
  have hB:b≡0 [MOD 3]:=Nat.modEq_zero_iff_dvd.mpr h3
  have hTm:t≡1 [MOD 3]:=by
    rw[hT]
    simpa using (hB.mul_right z).add_right 1
  have hZm:z^2≡e [MOD 3]:=by
    change z^2%3=e%3
    rw[Nat.pow_mod]
    dsimp[e]
    have hR:z%3=0 ∨ z%3=1 ∨ z%3=2:=by omega
    rcases hR with h|h|h <;> simp[Nat.dvd_iff_mod_eq_zero,h]
  have hSq:(t+1)^2=4*t+b^2*z^2:=by
    rw[hT]
    ring
  refine ⟨hTm,?_⟩
  rw[hSq]
  have H:=hZm.mul_left' (b^2)
  rw[mul_comm (b^2) 3] at H
  exact H.add_left (4*t)

/-- The first nonzero ternary correction to the squared sum of divisors
is exactly the count of factors with the least ternary depth. This applies
for every common divisor b of t−1 with 3|b, not just b=3 or b=9. -/
theorem ternary_square178 (S:Finset ℕ)(b:ℕ)(hb:0 < b)(h3:3∣b)
    (h:∀ t∈S,2 ≤ t ∧ b∣t-1):
    pProd174 S≡1 [MOD 3] ∧
      (pPlus174 S)^2≡4^S.card*pProd174 S+b^2*ternaryCount178 b S [MOD 3*b^2] := by
  induction S using Finset.induction_on with
  |empty=>simp[pProd174,pPlus174,ternaryCount178,Nat.ModEq]
  | @insert t S ht ih=>
    have hT:=h t (Finset.mem_insert_self _ _)
    obtain ⟨hTm,hTs⟩:=ternary_single178 b t hb h3 hT.1 hT.2
    obtain ⟨hP,hPlus⟩:=ih (fun x hx=>h x (Finset.mem_insert_of_mem hx))
    let c:=ternaryCount178 b S
    let e:=if 3∣(t-1)/b then 0 else 1
    let Q:=b^2
    have hQm:Q≡0 [MOD 3]:=Nat.modEq_zero_iff_dvd.mpr (h3.trans (dvd_pow_self b (by decide:2≠0)))
    have h4:4≡1 [MOD 3]:=by decide
    have h4k:4^S.card≡1 [MOD 3]:=by simpa using h4.pow S.card
    have hpP:pProd174 (insert t S)=t*pProd174 S:=by simp[pProd174,Finset.prod_insert ht]
    have hpS:pPlus174 (insert t S)=(t+1)*pPlus174 S:=by simp[pPlus174,Finset.prod_insert ht]
    have hCt:ternaryCount178 b (insert t S)=e+c:=by simp[ternaryCount178,Finset.sum_insert ht,e,c]
    refine ⟨?_,?_⟩
    · rw[hpP]
      simpa using hTm.mul hP
    · rw[hpS,mul_pow,Finset.card_insert_of_notMem ht,hpP,hCt]
      change (t+1)^2*(pPlus174 S)^2≡4^(S.card+1)*(t*pProd174 S)+Q*(e+c) [MOD 3*Q]
      have H1:(t+1)^2*(pPlus174 S)^2≡(4*t+Q*e)*(4^S.card*pProd174 S+Q*c) [MOD 3*Q]:=hTs.mul hPlus
      have H2:4*t*c+4^S.card*pProd174 S*e+Q*e*c≡c+e [MOD 3]:=by
        have I:4*t*c≡(1*1)*c [MOD 3]:=(h4.mul hTm).mul_right c
        have J:4^S.card*pProd174 S*e≡(1*1)*e [MOD 3]:=(h4k.mul hP).mul_right e
        have L:Q*e*c≡0*e*c [MOD 3]:=(hQm.mul_right e).mul_right c
        simpa using (I.add J).add L
      have H3:=H2.mul_left' Q
      rw[mul_comm Q 3] at H3
      have hAlg:(4*t+Q*e)*(4^S.card*pProd174 S+Q*c)=
          4^(S.card+1)*(t*pProd174 S)+Q*(4*t*c+4^S.card*pProd174 S*e+Q*e*c):=by
        rw[pow_succ]
        ring
      rw[hAlg] at H1
      exact H1.trans (by simpa[add_comm c e] using H3.add_left (4^(S.card+1)*(t*pProd174 S)))

private theorem ternary_phi_dvd178 (S:Finset ℕ)(b:ℕ)(h3:3∣b)(hk:3 ≤ S.card)
    (h:∀ t∈S,b∣t-1):3*b^2∣pMinus174 S:=by
  have H:(b^S.card)∣pMinus174 S:=by
    have J:=Finset.prod_dvd_prod_of_dvd (s:=S) (fun _=>b) (fun t=>t-1) h
    simpa[pMinus174,Finset.prod_const] using J
  have I:3*b^2∣b^3:=by
    have J:=Nat.mul_dvd_mul h3 (dvd_refl (b^2))
    convert J using 1 <;> ring
  exact I.trans ((pow_dvd_pow b hk).trans H)

/-- Eliminate both squarefree cofactor moments modulo the next ternary
power. The coefficient on the count is exactly one because the two
normalizing coefficients have square one modulo three. -/
theorem ternary_moment178 (S:Finset ℕ)(b A β B D γ C:ℕ)
    (hb:0 < b)(h3:3∣b)(hk:3 ≤ S.card)(h:∀ t∈S,2 ≤ t ∧ b∣t-1)
    (hUnit:(A*γ)^2≡1 [MOD 3])
    (hPhi:A*pProd174 S=β*pMinus174 S+B)
    (hSig:γ*pPlus174 S=D*pProd174 S+C):
    (D*B+A*C)^2≡4^S.card*A*γ^2*B+b^2*ternaryCount178 b S [MOD 3*b^2] := by
  let Q:=b^2
  let L:=3*Q
  let M:=pProd174 S
  let Z:=pPlus174 S
  let c:=ternaryCount178 b S
  have hPhiD:L∣pMinus174 S:=ternary_phi_dvd178 S b h3 hk (fun t ht=>(h t ht).2)
  have hAM:A*M≡B [MOD L]:=by
    change A*pProd174 S≡B [MOD L]
    rw[hPhi]
    have H:β*pMinus174 S≡0 [MOD L]:=Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hPhiD _)
    simpa using H.add_right B
  have hAZ:A*γ*Z≡D*B+A*C [MOD L]:=by
    have he:A*γ*Z=D*(A*M)+A*C:=by
      dsimp[M,Z];linear_combination A*hSig
    rw[he]
    exact (hAM.mul_left D).add_right (A*C)
  have hZ:Z^2≡4^S.card*M+Q*c [MOD L]:=(ternary_square178 S b hb h3 h).2
  have H1:(D*B+A*C)^2≡(A*γ)^2*Z^2 [MOD L]:=by
    have E:=hAZ.symm.pow 2
    simpa only[mul_pow] using E
  have H2: (A*γ)^2*Z^2≡(A*γ)^2*(4^S.card*M+Q*c) [MOD L]:=hZ.mul_left _
  have H3:(A*γ)^2*(4^S.card*M+Q*c)=4^S.card*A*γ^2*(A*M)+Q*((A*γ)^2*c):=by ring
  have H4:4^S.card*A*γ^2*(A*M)≡4^S.card*A*γ^2*B [MOD L]:=hAM.mul_left _
  have H5:Q*((A*γ)^2*c)≡Q*c [MOD L]:=by
    have I:((A*γ)^2*c)≡c [MOD 3]:=by simpa using hUnit.mul_right c
    have J:=I.mul_left' Q
    rw[mul_comm Q 3] at J
    exact J
  rw[H3] at H2
  exact H1.trans (H2.trans (H4.add H5))

/-- The fixed product AB is never square: it lies strictly between
(r(r−1)+3)^2 and (r(r−1)+4)^2. -/
theorem carrier_nonsquare178 (r x:ℕ)(hr:3 ≤ r):x^2≠(r-1)*carrier152 r:=by
  let n:=r*(r-1)+3
  have hr1:1 ≤ r:=by omega
  have hrZ:(3:ℤ) ≤ r:=by exact_mod_cast hr
  have hLo:n^2 < (r-1)*carrier152 r:=by
    dsimp[n,carrier152]
    zify[hr1]
    nlinarith only[hrZ]
  have hHi:(r-1)*carrier152 r < (n+1)^2:=by
    dsimp[n,carrier152]
    zify[hr1]
    nlinarith only[sq_nonneg ((r:ℤ)-2)]
  intro he
  by_cases hx:x ≤ n
  · have H:=Nat.pow_le_pow_left hx 2
    omega
  · have H:=Nat.pow_le_pow_left (show n+1 ≤ x by omega) 2
    omega

private theorem carrier_difference_nonzero178 (r p q k B:ℕ)(hr:3 ≤ r)(hp:0 < p)(hq:0 < q)
    (hBM:B*(p*q)=carrier152 r):
    let A:=(r-1)*(p*q)
    let D:=(r^2+r+1)*(p*q)^2
    let γ:=gamma154 r p q
    let C:=sigmaCarrier154 r
    (D*B+A*C)^2 ≠ 4^k*A*γ^2*B:=by
  dsimp only
  let A:=(r-1)*(p*q)
  let D:=(r^2+r+1)*(p*q)^2
  let γ:=gamma154 r p q
  let C:=sigmaCarrier154 r
  let Y:=D*B+A*C
  let T:=2^k*γ
  have hAB:A*B=(r-1)*carrier152 r:=by dsimp[A];rw[←hBM];ring
  have hγ:0 < γ:=by dsimp[γ,gamma154];positivity
  have hT:0 < T:=Nat.mul_pos (pow_pos (by decide) _) hγ
  intro he
  have hE:Y^2=T^2*(A*B):=by
    change Y^2=4^k*A*γ^2*B at he
    rw[he]
    dsimp[T]
    rw[mul_pow,←pow_mul,mul_comm k 2,pow_mul]
    norm_num
    ring
  have hD:T^2∣Y^2:=⟨A*B,hE⟩
  have hd:T∣Y:=(Nat.pow_dvd_pow_iff (by decide:2≠0)).mp hD
  obtain ⟨z,hz⟩:=hd
  rw[hz,mul_pow] at hE
  have hZ:z^2=A*B:=Nat.eq_of_mul_eq_mul_left (pow_pos hT _) hE
  exact carrier_nonsquare178 r z hr (hZ.trans hAB)

/-- The first character vanishes precisely when three divides the count.
The preceding power still divides the nonzero difference, yielding an
explicit bound for every common ternary depth. -/
theorem ternary_character178 (X Y Q c:ℕ)(hQ:0 < Q)(hNe:X≠Y)
    (h:X≡Y+Q*c [MOD 3*Q]):
    X≡Y [MOD Q] ∧ (X≡Y [MOD 3*Q]↔3∣c) ∧ Q ≤ max X Y:=by
  have h0:Q*c≡0 [MOD Q]:=Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hBase:X≡Y [MOD Q]:=(h.of_dvd (dvd_mul_left _ _)).trans (by simpa using h0.add_left Y)
  have hExact:(X≡Y [MOD 3*Q]↔3∣c):=by
    constructor
    · intro H
      have E:(Y+Q*c)≡Y [MOD 3*Q]:=h.symm.trans H
      have I:Q*c≡Q*0 [MOD Q*3]:=by
        have J:=Nat.ModEq.add_left_cancel' Y (show Y+Q*c≡Y+0 [MOD 3*Q] by simpa using E)
        simpa[mul_comm Q 3] using J
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.mul_left_cancel' hQ.ne' I)
    · intro H
      have I:c≡0 [MOD 3]:=Nat.modEq_zero_iff_dvd.mpr H
      have J:=I.mul_left' Q
      rw[mul_comm Q 3] at J
      exact h.trans (by simpa using J.add_left Y)
  have hBound:Q ≤ max X Y:=by
    by_contra! hContra
    exact hNe (hBase.eq_of_lt_of_lt ((le_max_left _ _).trans_lt hContra) ((le_max_right _ _).trans_lt hContra))
  exact ⟨hBase,hExact,hBound⟩

/-- The nonminimal-depth factors each supply an additional factor of 3
in the totient, so its full guaranteed divisibility also retains the count. -/
theorem ternary_phi_extra178 (S:Finset ℕ)(b:ℕ)(hb:0 < b)
    (h:∀ t∈S,b∣t-1):b^S.card*3^(S.card-ternaryCount178 b S)∣pMinus174 S:=by
  let E:=fun t:ℕ=>if 3∣(t-1)/b then 1 else 0
  let c:=ternaryCount178 b S
  let d:=∑ t∈S,E t
  have hCD:c+d=S.card:=by
    dsimp[c,d,ternaryCount178]
    rw[←Finset.sum_add_distrib]
    have I:(∑ t∈S,((if 3∣(t-1)/b then 0 else 1)+E t))=∑ _∈S,(1:ℕ):=by
      apply Finset.sum_congr rfl
      intro t ht
      dsimp[E]
      split <;> simp_all
    rw[I]
    simp
  have Hd:(∏ t∈S,b*3^E t)∣pMinus174 S:=by
    apply Finset.prod_dvd_prod_of_dvd
    intro t ht
    have H:=h t ht
    have I:=Nat.div_mul_cancel H
    by_cases h3:3∣(t-1)/b
    · have J:=Nat.mul_dvd_mul (dvd_refl b) h3
      change b*3^(if 3∣(t-1)/b then 1 else 0)∣t-1
      rw[if_pos h3,pow_one]
      rwa[mul_comm b ((t-1)/b),I] at J
    · change b*3^(if 3∣(t-1)/b then 1 else 0)∣t-1
      simpa[h3] using H
  rw[Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow_eq_pow_sum] at Hd
  change b^S.card*3^d∣pMinus174 S at Hd
  have hEq:S.card-c=d:=by omega
  change b^S.card*3^(S.card-c)∣pMinus174 S
  rwa[hEq]

/-- The preceding ternary count is the mod-three shadow of this stronger
sum-of-squares character for any common divisor b of t−1. -/
private def depthSquares178 (b:ℕ)(S:Finset ℕ):ℕ:=∑ t∈S,((t-1)/b)^2

theorem cubic_square178 (S:Finset ℕ)(b:ℕ)(hb:0 < b)
    (h:∀ t∈S,2 ≤ t ∧ b∣t-1):
    pProd174 S≡1 [MOD b] ∧
      4*(pPlus174 S)^2≡4^(S.card+1)*pProd174 S+b^2*4^S.card*depthSquares178 b S [MOD b*b^2] := by
  induction S using Finset.induction_on with
  |empty=>simp[pProd174,pPlus174,depthSquares178,Nat.ModEq]
  | @insert t S ht ih=>
    obtain ⟨hT,hDiv⟩:=h t (Finset.mem_insert_self _ _)
    obtain ⟨hP,hPlus⟩:=ih (fun x hx=>h x (Finset.mem_insert_of_mem hx))
    let z:=(t-1)/b
    let Q:=b^2
    let P:=pProd174 S
    let V:=depthSquares178 b S
    have hZ:z*b=t-1:=Nat.div_mul_cancel hDiv
    have hEq:t=b*z+1:=by
      have H:=Nat.sub_add_cancel (show 1 ≤ t by omega)
      nlinarith only[hZ,H]
    have hTm:t≡1 [MOD b]:=by rw[hEq];exact Nat.ModEq.modulus_mul_add
    have hQm:Q≡0 [MOD b]:=Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self b (by decide))
    have hSq:(t+1)^2=4*t+Q*z^2:=by rw[hEq];dsimp[Q];ring
    have hpP:pProd174 (insert t S)=t*P:=by simp[pProd174,Finset.prod_insert ht,P]
    have hpS:pPlus174 (insert t S)=(t+1)*pPlus174 S:=by simp[pPlus174,Finset.prod_insert ht]
    have hV:depthSquares178 b (insert t S)=z^2+V:=by simp[depthSquares178,Finset.sum_insert ht,z,V]
    refine ⟨?_,?_⟩
    · rw[hpP]
      simpa using hTm.mul hP
    · rw[hpS,hpP,hV,Finset.card_insert_of_notMem ht]
      change 4*((t+1)*pPlus174 S)^2≡4^(S.card+1+1)*(t*P)+Q*4^(S.card+1)*(z^2+V) [MOD b*Q]
      rw[show 4*((t+1)*pPlus174 S)^2=(t+1)^2*(4*(pPlus174 S)^2) by ring]
      have H1:(t+1)^2*(4*(pPlus174 S)^2)≡(t+1)^2*(4^(S.card+1)*P+Q*4^S.card*V) [MOD b*Q]:=hPlus.mul_left _
      rw[hSq] at H1 ⊢
      have hAlg:(4*t+Q*z^2)*(4^(S.card+1)*P+Q*4^S.card*V)=
          4^(S.card+1+1)*(t*P)+Q*(4^(S.card+1)*(t*V+P*z^2)+Q*z^2*4^S.card*V):=by
        rw[pow_succ 4 (S.card+1),pow_succ 4 S.card]
        ring
      rw[hAlg] at H1
      have H2:4^(S.card+1)*(t*V+P*z^2)+Q*z^2*4^S.card*V≡4^(S.card+1)*(z^2+V) [MOD b]:=by
        have I:t*V+P*z^2≡1*V+1*z^2 [MOD b]:=(hTm.mul_right V).add (hP.mul_right (z^2))
        have J:=I.mul_left (4^(S.card+1))
        have K:=((hQm.mul_right (z^2)).mul_right (4^S.card)).mul_right V
        simpa[add_comm z V,add_comm (z^2) V] using J.add K
      have H3:=H2.mul_left' Q
      rw[mul_comm Q b] at H3
      exact H1.trans (by simpa[mul_assoc] using H3.add_left (4^(S.card+1+1)*(t*P)))

/-- For any common divisor b≥2 of the cofactor-prime predecessors,
the third power b³ is an exact modulus for the square character. -/
theorem cubic_moment178 (S:Finset ℕ)(b A β B D γ C:ℕ)
    (hb:0 < b)(hk:3 ≤ S.card)(h:∀ t∈S,2 ≤ t ∧ b∣t-1)
    (hPhi:A*pProd174 S=β*pMinus174 S+B)
    (hSig:γ*pPlus174 S=D*pProd174 S+C):
    4*(D*B+A*C)^2≡4^(S.card+1)*A*γ^2*B+b^2*(A*γ)^2*4^S.card*depthSquares178 b S [MOD b*b^2] := by
  let Q:=b^2
  let L:=b*Q
  let M:=pProd174 S
  let Z:=pPlus174 S
  let c:=depthSquares178 b S
  have hPhiD:L∣pMinus174 S:=by
    have H:(b^S.card)∣pMinus174 S:=by
      have J:=Finset.prod_dvd_prod_of_dvd (s:=S) (fun _=>b) (fun t=>t-1) (fun t ht=>(h t ht).2)
      simpa[pMinus174,Finset.prod_const] using J
    have I:b^3∣b^S.card:=pow_dvd_pow b hk
    have E:L=b^3:=by dsimp[L,Q];ring
    rw[E];exact I.trans H
  have hAM:A*M≡B [MOD L]:=by
    change A*pProd174 S≡B [MOD L]
    rw[hPhi]
    have H:β*pMinus174 S≡0 [MOD L]:=Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hPhiD _)
    simpa using H.add_right B
  have hAZ:A*γ*Z≡D*B+A*C [MOD L]:=by
    have he:A*γ*Z=D*(A*M)+A*C:=by dsimp[M,Z];linear_combination A*hSig
    rw[he]
    exact (hAM.mul_left D).add_right (A*C)
  have hZ:4*Z^2≡4^(S.card+1)*M+Q*4^S.card*c [MOD L]:=(cubic_square178 S b hb h).2
  have H1:4*(D*B+A*C)^2≡(A*γ)^2*(4*Z^2) [MOD L]:=by
    have E:=(hAZ.symm.pow 2).mul_left 4
    simpa only[mul_pow,mul_assoc,mul_comm,mul_left_comm] using E
  have H2:(A*γ)^2*(4*Z^2)≡(A*γ)^2*(4^(S.card+1)*M+Q*4^S.card*c) [MOD L]:=hZ.mul_left _
  have H3:(A*γ)^2*(4^(S.card+1)*M+Q*4^S.card*c)=
      4^(S.card+1)*A*γ^2*(A*M)+Q*(A*γ)^2*4^S.card*c:=by ring
  have H4:4^(S.card+1)*A*γ^2*(A*M)≡4^(S.card+1)*A*γ^2*B [MOD L]:=hAM.mul_left _
  rw[H3] at H2
  exact H1.trans (H2.trans (H4.add_right (Q*(A*γ)^2*4^S.card*c)))

private theorem prime_three164 {p:ℕ}(hp:p.Prime)(h:3 < p):p%3≠0:=by
  intro E
  have I:=Nat.dvd_of_mod_eq_zero E
  rcases (Nat.dvd_prime hp).mp I with H|H <;> omega

private theorem mod_three_cases164 {x:ℕ}(h:x%3≠0):
    (x:ZMod 3)=1 ∨ (x:ZMod 3)=2:=by
  have E:x%3=1 ∨ x%3=2:=by omega
  rcases E with I|I
  · left;exact (ZMod.natCast_eq_natCast_iff' x 1 3).mpr I
  · right;exact (ZMod.natCast_eq_natCast_iff' x 2 3).mpr I

private theorem cofactor_three_residues178 {r p q m B:ℕ}
    (hr:r.Prime)(hp:p.Prime)(hq:q.Prime)(hR:4096 ≤ r)(hrp:r < p)(hpq:p < q)
    (hm:m ≠ 0)(he:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hm0:¬3∣m)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    p%3=2 ∧ q%3=2 ∧ (∀ t ∈ m.primeFactors,t%3=1) ∧
    ¬3∣gamma154 r p q*σ 1 m:=by
  have hr0:=prime_three164 hr (by omega)
  have hp0:=prime_three164 hp (by omega)
  have hq0:=prime_three164 hq (by omega)
  have hmz:(m:ZMod 3)≠0:=fun H=>hm0 ((ZMod.natCast_eq_zero_iff m 3).mp H)
  have hWsq:(((p:ZMod 3)*q)^2)=1:=by
    rcases mod_three_cases164 hp0 with P|P <;> rcases mod_three_cases164 hq0 with Q|Q <;> rw[P,Q] <;> decide
  have hNon:¬3∣gamma154 r p q*σ 1 m:=by
    intro H
    have E: ((gamma154 r p q*σ 1 m:ℕ):ZMod 3)=0:=(ZMod.natCast_eq_zero_iff _ 3).mpr H
    rw[hS] at E
    unfold sigmaCarrier154 at E
    push_cast at E
    rw[hWsq] at E
    rcases mod_three_cases164 hr0 with R|R
    · rw[R] at E
      norm_num at E
      rw[show (3:ZMod 3)=0 by decide,zero_mul,zero_add,show (17:ZMod 3)=2 by decide] at E
      exact (by decide:(2:ZMod 3)≠0) E
    · rw[R] at E
      norm_num at E
      rw[show (7:ZMod 3)=1 by decide,one_mul,show (54:ZMod 3)=0 by decide,add_zero] at E
      exact hmz E
  have hQuad (t:ℕ)(ht:t%3≠0)(hD:t^2+t+1∣gamma154 r p q*σ 1 m):t%3=2:=by
    by_contra hn
    have E:t%3=1:=by omega
    have I:((t:ZMod 3)^2+t+1)=0:=by
      have J:(t:ZMod 3)=1:=(ZMod.natCast_eq_natCast_iff' t 1 3).mpr E
      rw[J];decide
    have D:3∣t^2+t+1:=(ZMod.natCast_eq_zero_iff _ 3).mp (by push_cast;exact I)
    exact hNon (D.trans hD)
  have hPr:p%3=2:=hQuad p hp0 (by unfold gamma154;exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _)
  have hQr:q%3=2:=hQuad q hq0 (by unfold gamma154;exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _)
  have hT (t:ℕ)(ht:t ∈ m.primeFactors):t%3=1:=by
    have hT0:t%3≠0:=by
      intro H
      exact hm0 ((Nat.dvd_of_mod_eq_zero H).trans (Nat.dvd_of_mem_primeFactors ht))
    by_contra hn
    have D:3∣t+1:=by omega
    have J:t+1∣σ 1 m:=by rw[(squarefree_moments154 hm he).2];exact Finset.dvd_prod_of_mem _ ht
    exact hNon (dvd_mul_of_dvd_right (D.trans J) _)
  exact ⟨hPr,hQr,hT,hNon⟩

private theorem cofactor_mod_three164 {m:ℕ}(hm:m ≠ 0)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hT:∀ t ∈ m.primeFactors,t%3=1):
    m%3=1 ∧ (σ 1 m)%3=2^m.primeFactors.card%3 ∧
      3^m.primeFactors.card∣m.totient:=by
  have P:(m:ZMod 3)=1:=by
    rw[←product156 hm he,Nat.cast_prod]
    have I (t:ℕ)(ht:t ∈ m.primeFactors):(t:ZMod 3)=1:=(ZMod.natCast_eq_natCast_iff' t 1 3).mpr (hT t ht)
    rw[Finset.prod_congr rfl I]
    simp
  have S:((σ 1 m:ℕ):ZMod 3)=((2:ZMod 3)^m.primeFactors.card):=by
    rw[(squarefree_moments154 hm he).2,Nat.cast_prod]
    have I (t:ℕ)(ht:t ∈ m.primeFactors):((t+1:ℕ):ZMod 3)=2:=by
      have E:(t:ZMod 3)=1:=(ZMod.natCast_eq_natCast_iff' t 1 3).mpr (hT t ht)
      push_cast;rw[E];decide
    rw[Finset.prod_congr rfl I,Finset.prod_const]
  refine ⟨(ZMod.natCast_eq_natCast_iff' m 1 3).mp P,?_,?_⟩
  · apply (ZMod.natCast_eq_natCast_iff' _ _ 3).mp
    push_cast
    exact S
  · rw[(squarefree_moments154 hm he).1]
    have D: (∏ t ∈ m.primeFactors,(3:ℕ))∣∏ t ∈ m.primeFactors,(t-1):=
      Finset.prod_dvd_prod_of_dvd _ _ (fun t ht=>by have E:=hT t ht;omega)
    simpa only[Finset.prod_const] using D

/-- Eliminate r ≡ 1 mod3 in the normalized two-square sector using
the carrier modulo 9. -/
private theorem r_three164 {r p q m B:ℕ}(hR:1 ≤ r)(hr0:r%3≠0)
    (hp:p%3=2)(hq:q%3=2)(hm:m%3=1)(hPhi:9∣m.totient)
    (hBM:B*(p*q)=carrier152 r)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B):
    r%3=2:=by
  let W:=p*q
  have hW3:W%3=1:=by dsimp[W];rw[Nat.mul_mod,hp,hq]
  by_contra hn
  have hr:r%3=1:=by omega
  have E:(r-1)*W^2*m=carrier152 r+W*beta154 r p q*m.totient:=by
    change B*W=carrier152 r at hBM
    change (r-1)*W*m=beta154 r p q*m.totient+B at hP
    have I:=congrArg (fun x:ℕ=>W*x) hP
    nlinarith only[I,hBM]
  have hMod:((r:ZMod 9)-1)*(W:ZMod 9)^2*m=(r:ZMod 9)^2*((r:ZMod 9)-1)+6*r+6:=by
    have I:=congrArg (fun x:ℕ=>(x:ZMod 9)) E
    unfold carrier152 at I
    push_cast [Nat.cast_sub hR] at I
    rw[(ZMod.natCast_eq_zero_iff _ 9).mpr hPhi,mul_zero,add_zero] at I
    exact I
  have hR3:r%9=1 ∨ r%9=4 ∨ r%9=7:=by omega
  have hW9:W%9=1 ∨ W%9=4 ∨ W%9=7:=by omega
  have hM9:m%9=1 ∨ m%9=4 ∨ m%9=7:=by omega
  rw[←ZMod.natCast_mod r 9,←ZMod.natCast_mod W 9,←ZMod.natCast_mod m 9] at hMod
  rcases hR3 with R|R|R <;> rcases hW9 with W'|W'|W' <;> rcases hM9 with M|M|M <;>
    rw[R,W',M] at hMod <;> revert hMod <;> decide

private theorem two_pow_three164 (k:ℕ):2^k%3=if Even k then 1 else 2 := by
  induction k with
  | zero=>decide
  | succ k ih=>
    rw[pow_succ,Nat.mul_mod,ih]
    by_cases h:Even k
    · have hNext:¬Even (k+1):=by rw[Nat.even_iff];have H:=Nat.even_iff.mp h;omega
      rw[if_pos h,if_neg hNext] <;> decide
    · have hNext:Even (k+1):=by rw[Nat.even_iff];have H:¬k%2=0:=fun J=>h (Nat.even_iff.mpr J);omega
      rw[if_neg h,if_pos hNext] <;> decide

private theorem even_support164 {r p q m:ℕ}(hr:r%3=2)(hp:p%3=2)(hq:q%3=2)
    (hm:m%3=1)(hSig:(σ 1 m)%3=2^m.primeFactors.card%3)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    Even m.primeFactors.card:=by
  have E:=congrArg (fun x:ℕ=>(x:ZMod 3)) hS
  unfold gamma154 sigmaCarrier154 at E
  push_cast at E
  have R:(r:ZMod 3)=2:=(ZMod.natCast_eq_natCast_iff' r 2 3).mpr hr
  have P:(p:ZMod 3)=2:=(ZMod.natCast_eq_natCast_iff' p 2 3).mpr hp
  have Q:(q:ZMod 3)=2:=(ZMod.natCast_eq_natCast_iff' q 2 3).mpr hq
  have M:(m:ZMod 3)=1:=(ZMod.natCast_eq_natCast_iff' m 1 3).mpr hm
  rw[R,P,Q,M] at E
  norm_num at E
  rw[show (196:ZMod 3)=1 by decide,one_mul,show (166:ZMod 3)=1 by decide] at E
  have F:(σ 1 m)%3=1:=(ZMod.natCast_eq_natCast_iff' _ 1 3).mp E
  rw[two_pow_three164] at hSig
  by_contra hn
  rw[if_neg hn] at hSig
  omega


private theorem base_not_three178 {u r s p q m:ℕ}(hr:r.Prime)(hs:s.Prime)
    (hR:4096 ≤ r)(hrp:r < p)(hpq:p < q)(hm:1 < m)
    (hU:u=p^2*q^2*m)(hAB:u+6=r^2*s):¬3∣m:=by
  have hP:r^2 ≤ p^2:=Nat.pow_le_pow_left hrp.le _
  have hQ:(2:ℕ)^2 ≤ q^2:=Nat.pow_le_pow_left (by omega) _
  have hPQ:=Nat.mul_le_mul hP hQ
  have hMass:=Nat.mul_le_mul_left (p^2*q^2) (show 1 ≤ m by omega)
  have hs3:3 < s:=by
    by_contra! hContra
    have H:=Nat.mul_le_mul_left (r^2) hContra
    rw[←hAB,hU] at H
    norm_num at hPQ hMass
    nlinarith only[hPQ,hMass,H]
  intro hd
  have hu3:3∣u:=by rw[hU];exact dvd_mul_of_dvd_right hd _
  have H:3∣r^2*s:=by rw[←hAB];exact dvd_add hu3 (by decide)
  rcases Nat.prime_three.dvd_mul.mp H with H|H
  · have H0:3∣r:=by rw[pow_two] at H; rcases Nat.prime_three.dvd_mul.mp H with H|H <;> exact H
    exact (prime_three164 hr (by omega)) (Nat.mod_eq_zero_of_dvd H0)
  · exact (prime_three164 hs hs3) (Nat.mod_eq_zero_of_dvd H)

/-- The square normalization coefficient is one modulo three. -/
private theorem coeff_three178 {r p q:ℕ}(hr:r%3=2)(hp:p%3=2)(hq:q%3=2):
    (((r-1)*(p*q))*gamma154 r p q)^2≡1 [MOD 3]:=by
  have hR:r≡2 [MOD 3]:=by simpa[Nat.ModEq] using hr
  have hP:p≡2 [MOD 3]:=by simpa[Nat.ModEq] using hp
  have hQ:q≡2 [MOD 3]:=by simpa[Nat.ModEq] using hq
  have hR1:r-1≡1 [MOD 3]:=by change (r-1)%3=1;omega
  have hW:p*q≡1 [MOD 3]:=(hP.mul hQ).trans (by decide)
  have hGp:p^2+p+1≡1 [MOD 3]:=(((hP.pow 2).add hP).add_right 1).trans (by decide)
  have hGq:q^2+q+1≡1 [MOD 3]:=(((hQ.pow 2).add hQ).add_right 1).trans (by decide)
  have hR2:r^2≡1 [MOD 3]:=(hR.pow 2).trans (by decide)
  have hG:gamma154 r p q≡1 [MOD 3]:=by
    unfold gamma154
    simpa using hR2.mul (hGp.mul hGq)
  have H:=((hR1.mul hW).mul hG).pow 2
  simpa using H

/-- The cubic square character is valid for every common modulus b,
including mixed moduli, not only powers of three. -/
private def CubicRules178 (r p q m B:ℕ):Prop :=
  let S:=m.primeFactors
  let k:=S.card
  let A:=(r-1)*(p*q)
  let D:=(r^2+r+1)*(p*q)^2
  let γ:=gamma154 r p q
  let C:=sigmaCarrier154 r
  let X:=(D*B+A*C)^2
  let Y:=4^k*A*γ^2*B
  ∀ b:ℕ,2 ≤ b → (∀ t∈S,b∣t-1) →
    4*X≡4*Y+b^2*(A*γ)^2*4^k*depthSquares178 b S [MOD b*b^2] ∧
    b^2 ≤ 4*max X Y ∧
    (b.Coprime 4 → X≡Y [MOD b^2] ∧ b^2 ≤ max X Y)

theorem cubic_rules178 {r p q m B:ℕ}(hr:3 ≤ r)(hp:0 < p)(hq:0 < q)(hm:m≠0)
    (he:∀ t∈m.primeFactors,m.factorization t=1)(hk:3 ≤ m.primeFactors.card)
    (hBM:B*(p*q)=carrier152 r)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hSig:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    CubicRules178 r p q m B:=by
  try dsimp only
  intro b hb hAll
  let S:=m.primeFactors
  let k:=S.card
  let A:=(r-1)*(p*q)
  let D:=(r^2+r+1)*(p*q)^2
  let γ:=gamma154 r p q
  let C:=sigmaCarrier154 r
  let X:=(D*B+A*C)^2
  let Y:=4^k*A*γ^2*B
  let Q:=b^2
  have hNe:X≠Y:=carrier_difference_nonzero178 r p q k B hr hp hq hBM
  have hT:∀ t∈S,2 ≤ t ∧ b∣t-1:=fun t ht=>⟨(Nat.prime_of_mem_primeFactors ht).two_le,hAll t ht⟩
  obtain ⟨hMP,hMS⟩:=squarefree_moments154 hm he
  have hProd:pProd174 S=m:=product156 hm he
  have hMinus:pMinus174 S=m.totient:=hMP.symm
  have hPlus:pPlus174 S=σ 1 m:=hMS.symm
  have hPhi':A*pProd174 S=beta154 r p q*pMinus174 S+B:=by rw[hProd,hMinus];exact hPhi
  have hSig':γ*pPlus174 S=D*pProd174 S+C:=by rw[hProd,hPlus];exact hSig
  have hM:4*X≡4*Y+Q*(A*γ)^2*4^k*depthSquares178 b S [MOD b*Q]:=by
    have H:=cubic_moment178 S b A (beta154 r p q) B D γ C (by omega) hk hT hPhi' hSig'
    convert H using 1 <;> dsimp[X,Y,Q,k] <;> ring
  have hD:Q∣b*Q:=dvd_mul_left _ _
  have hZero:Q*(A*γ)^2*4^k*depthSquares178 b S≡0 [MOD Q]:=Nat.modEq_zero_iff_dvd.mpr (by
    refine ⟨(A*γ)^2*4^k*depthSquares178 b S,?_⟩;ring)
  have hBase:4*X≡4*Y [MOD Q]:=(hM.of_dvd hD).trans (by simpa using hZero.add_left (4*Y))
  have hBound:Q ≤ 4*max X Y:=by
    by_contra! hContra
    have hX:4*X < Q:=(Nat.mul_le_mul_left 4 (le_max_left X Y)).trans_lt hContra
    have hY:4*Y < Q:=(Nat.mul_le_mul_left 4 (le_max_right X Y)).trans_lt hContra
    have E:=hBase.eq_of_lt_of_lt hX hY
    exact hNe (by omega)
  refine ⟨hM,hBound,?_⟩
  intro hCop
  have hC:Q.Coprime 4:=hCop.pow_left 2
  have hB:X≡Y [MOD Q]:=Nat.ModEq.cancel_left_of_coprime hC hBase
  have hBound':Q ≤ max X Y:=by
    by_contra! hContra
    exact hNe (hB.eq_of_lt_of_lt ((le_max_left _ _).trans_lt hContra) ((le_max_right _ _).trans_lt hContra))
  exact ⟨hB,hBound'⟩

/-- The general ternary depth constraint depends only on the carrier
bases, support size and the count of factors of exact selected depth. -/
private def TernaryRules178 (r p q m B:ℕ):Prop :=
  let S:=m.primeFactors
  let k:=S.card
  let A:=(r-1)*(p*q)
  let D:=(r^2+r+1)*(p*q)^2
  let γ:=gamma154 r p q
  let C:=sigmaCarrier154 r
  let X:=(D*B+A*C)^2
  let Y:=4^k*A*γ^2*B
  X≠Y ∧ ∀ a:ℕ,1 ≤ a → (∀ t∈S,3^a∣t-1) →
    let b:=3^a
    let c:=ternaryCount178 b S
    b^k*3^(k-c)∣m.totient ∧
    A*m≡B [MOD b^k*3^(k-c)] ∧
    X≡Y+b^2*c [MOD 3*b^2] ∧
    X≡Y [MOD b^2] ∧
    (X≡Y [MOD 3*b^2]↔3∣c) ∧ b^2 ≤ max X Y

theorem ternary_rules178 {r p q m B:ℕ}(hr:3 ≤ r)(hp:0 < p)(hq:0 < q)(hm:m≠0)
    (he:∀ t∈m.primeFactors,m.factorization t=1)(hk:3 ≤ m.primeFactors.card)
    (hr3:r%3=2)(hp3:p%3=2)(hq3:q%3=2)
    (hBM:B*(p*q)=carrier152 r)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hSig:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    TernaryRules178 r p q m B:=by
  try dsimp only
  have hNe:=carrier_difference_nonzero178 r p q m.primeFactors.card B hr hp hq hBM
  dsimp only at hNe
  refine ⟨hNe,?_⟩
  intro a ha hAll
  try dsimp only
  let b:=3^a
  let S:=m.primeFactors
  let k:=S.card
  let A:=(r-1)*(p*q)
  let D:=(r^2+r+1)*(p*q)^2
  let γ:=gamma154 r p q
  let C:=sigmaCarrier154 r
  let X:=(D*B+A*C)^2
  let Y:=4^k*A*γ^2*B
  let c:=ternaryCount178 b S
  have hb:0 < b:=pow_pos (by decide) _
  have h3:3∣b:=dvd_pow_self 3 (by omega)
  have hT:∀ t∈S,2 ≤ t ∧ b∣t-1:=fun t ht=>⟨(Nat.prime_of_mem_primeFactors ht).two_le,hAll t ht⟩
  obtain ⟨hMP,hMS⟩:=squarefree_moments154 hm he
  have hProd:pProd174 S=m:=product156 hm he
  have hMinus:pMinus174 S=m.totient:=hMP.symm
  have hPlus:pPlus174 S=σ 1 m:=hMS.symm
  have hExtra:=ternary_phi_extra178 S b hb hAll
  change b^k*3^(k-c)∣pMinus174 S at hExtra
  rw[hMinus] at hExtra
  have hAM:A*m≡B [MOD b^k*3^(k-c)]:=by
    change (r-1)*(p*q)*m≡B [MOD b^k*3^(k-c)]
    rw[hPhi]
    have E:beta154 r p q*m.totient≡0 [MOD b^k*3^(k-c)]:=Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hExtra _)
    simpa using E.add_right B
  have hPhi':A*pProd174 S=beta154 r p q*pMinus174 S+B:=by rw[hProd,hMinus];exact hPhi
  have hSig':γ*pPlus174 S=D*pProd174 S+C:=by rw[hProd,hPlus];exact hSig
  have hUnit:(A*γ)^2≡1 [MOD 3]:=coeff_three178 hr3 hp3 hq3
  have hM:X≡Y+b^2*c [MOD 3*b^2]:=ternary_moment178 S b A (beta154 r p q) B D γ C hb h3 hk hT hUnit hPhi' hSig'
  have H:=ternary_character178 X Y (b^2) c (pow_pos hb _) hNe hM
  exact ⟨hExtra,hAM,hM,H⟩

/-- All large ordered two-square candidates get the all-depth ternary
rules, starting from the unconditional mod-three classification. -/
theorem ternary_refine178 {u r s p q m:ℕ}(hr:r.Prime)(hs:s.Prime)(hrs:r≠s)
    (hp:p.Prime)(hq:q.Prime)(hrp:r < p)(hpq:p < q)(hR:4096 ≤ r)
    (hm:1 < m)(he:∀ t∈m.primeFactors,m.factorization t=1)(hk:3 ≤ m.primeFactors.card)
    (hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m)(hab:u+6=r^2*s)
    (hPhi:(u+6).totient=u.totient+12)(hSig:σ 1 (u+6)=σ 1 u+4):
    ∃ B:ℕ,0 < B ∧ B < r ∧ B*(p*q)=carrier152 r ∧ r%3=2 ∧ p%3=2 ∧ q%3=2 ∧
      (∀ t∈m.primeFactors,t%3=1) ∧ Even m.primeFactors.card ∧ 4 ≤ m.primeFactors.card ∧
      TernaryRules178 r p q m B ∧ CubicRules178 r p q m B := by
  obtain ⟨B,hB,hBr,hBM,_,hP,hS⟩:=broad_carrier158 hr hs hrs hR hp hq hrp hpq hm hcp hcq hU hab hPhi hSig
  have hm0:m≠0:=by omega
  have hNot3:=base_not_three178 hr hs hR hrp hpq hm hU hab
  obtain ⟨hPr,hQr,hT,hNon⟩:=cofactor_three_residues178 (B:=B) hr hp hq hR hrp hpq hm0 he hNot3 hS
  obtain ⟨hM3,hSig3,hPhi3⟩:=cofactor_mod_three164 hm0 he hT
  have hPhi9:9∣m.totient:=by
    have I:(3:ℕ)^2∣3^m.primeFactors.card:=pow_dvd_pow 3 (by omega)
    exact I.trans hPhi3
  have hR3:=r_three164 hr.one_le (prime_three164 hr (by omega)) hPr hQr hM3 hPhi9 hBM hP
  have hEven:=even_support164 hR3 hPr hQr hM3 hSig3 hS
  have h4:4 ≤ m.primeFactors.card:=by obtain ⟨j,hj⟩:=hEven;omega
  exact ⟨B,hB,hBr,hBM,hR3,hPr,hQr,hT,hEven,h4,ternary_rules178 (by omega) hp.pos hq.pos hm0 he hk hR3 hPr hQr hBM hP hS,
    cubic_rules178 (by omega) hp.pos hq.pos hm0 he hk hBM hP hS⟩

private def primCarrier178 (r:ℕ):ℕ:=r^4+4*r^2+7*r+6
private def primX178 (r p q:ℕ):ℕ:=(p*q)^2*(primCarrier178 r)^2
private def primY178 (r p q k:ℕ):ℕ:=
    4^(k-1)*r^2*((p^2+p+1)*(q^2+q+1))^2*(r-1)*carrier152 r

/-- The quotient B cancels out of the cubic carrier character exactly. -/
theorem primitive_identity178 (r p q k B:ℕ)(hr:1≤r)(hk:1≤k)
    (hBM:B*(p*q)=carrier152 r):
    let A:=(r-1)*(p*q)
    let D:=(r^2+r+1)*(p*q)^2
    let γ:=gamma154 r p q
    let C:=sigmaCarrier154 r
    (D*B+A*C)^2=4*r^2*primX178 r p q ∧
      4^k*A*γ^2*B=4*r^2*primY178 r p q k:=by
  dsimp only
  let W:=p*q
  let A:=(r-1)*W
  let D:=(r^2+r+1)*W^2
  let γ:=gamma154 r p q
  let C:=sigmaCarrier154 r
  have hP:D*B+A*C=2*r*W*primCarrier178 r:=by
    have H:D*B=(r^2+r+1)*W*carrier152 r:=by
      dsimp[D,W];rw[←hBM];ring
    rw[H]
    dsimp[A,C,sigmaCarrier154,primCarrier178,carrier152]
    zify[hr]
    ring
  have hX:(D*B+A*C)^2=4*r^2*primX178 r p q:=by
    rw[hP];dsimp[W,primX178];ring
  have hAB:A*B=(r-1)*carrier152 r:=by dsimp[A,W];rw[←hBM];ring
  have hK:4^k=4*4^(k-1):=by rw[←pow_succ',Nat.sub_add_cancel hk]
  have hY:4^k*A*γ^2*B=4*r^2*primY178 r p q k:=by
    calc
      4^k*A*γ^2*B=4^k*γ^2*(A*B):=by ring
      _=4*r^2*primY178 r p q k:=by
        rw[hAB,hK];dsimp[γ,gamma154,primY178];ring
  exact ⟨hX,hY⟩

/-- For ternary depths the common factor 4r² is a unit and is itself
one modulo three, so the exact count character is unchanged by division. -/
theorem primitive_ternary178 (r p q k B a c:ℕ)(hr:3≤r)(hr3:r%3=2)(hk:1≤k)(ha:1≤a)
    (hBM:B*(p*q)=carrier152 r)
    (hNe:((r^2+r+1)*(p*q)^2*B+(r-1)*(p*q)*sigmaCarrier154 r)^2≠4^k*((r-1)*(p*q))*(gamma154 r p q)^2*B)
    (h:((r^2+r+1)*(p*q)^2*B+(r-1)*(p*q)*sigmaCarrier154 r)^2≡
      4^k*((r-1)*(p*q))*(gamma154 r p q)^2*B+(3^a)^2*c [MOD 3*(3^a)^2]):
    let X:=primX178 r p q
    let Y:=primY178 r p q k
    let Q:=(3^a)^2
    X≠Y ∧ X≡Y+Q*c [MOD 3*Q] ∧ X≡Y [MOD Q] ∧
      (X≡Y [MOD 3*Q]↔3∣c) ∧ Q≤ max X Y:=by
  dsimp only
  let X:=primX178 r p q
  let Y:=primY178 r p q k
  let Q:=(3^a)^2
  let L:=3*Q
  let T:=4*r^2
  obtain ⟨hX,hY⟩:=primitive_identity178 r p q k B (by omega) hk hBM
  rw[hX,hY] at hNe h
  have hT:0<T:=by dsimp[T];positivity
  have hNe':X≠Y:=by
    intro H
    change T*X≠T*Y at hNe
    exact hNe (congrArg (fun z=>T*z) H)
  have hT3:T≡1 [MOD 3]:=by
    dsimp[T,Nat.ModEq]
    rw[Nat.mul_mod,Nat.pow_mod,hr3]
  have hC3:Nat.Coprime 3 T:=Nat.prime_three.coprime_iff_not_dvd.mpr (fun H=>by
    have E:=Nat.mod_eq_zero_of_dvd H
    change T%3=1 at hT3
    omega)
  have hC:Nat.Coprime L T:=by
    have E:L=3^(a*2+1):=by dsimp[L,Q];rw[←pow_mul,←pow_succ']
    rw[E]
    exact hC3.pow_left _
  have hLift:Q*c≡T*Q*c [MOD L]:=by
    have E:=hT3.symm.mul_right' Q
    have F:=E.mul_right c
    simpa only[one_mul] using F
  have hM:T*X≡T*Y+Q*c [MOD L]:=h
  have hM':T*X≡T*(Y+Q*c) [MOD L]:=by
    have E:=hM.trans (hLift.add_left (T*Y))
    simpa only[mul_add,mul_assoc] using E
  have hF:X≡Y+Q*c [MOD L]:=Nat.ModEq.cancel_left_of_coprime hC hM'
  exact ⟨hNe',hF,ternary_character178 X Y Q c (pow_pos (pow_pos (by decide) _) _) hNe' hF⟩

private def primU179 (r p q:ℕ):ℕ:=(p*q)*primCarrier178 r
private def primV179 (r p q k:ℕ):ℕ:=2^(k-1)*r*((p^2+p+1)*(q^2+q+1))
private def primC179 (r:ℕ):ℕ:=(r-1)*carrier152 r

private theorem primSquares179 (r p q k:ℕ):
    primX178 r p q=(primU179 r p q)^2 ∧
    primY178 r p q k=(primV179 r p q k)^2*primC179 r:=by
  constructor
  · dsimp[primX178,primU179];ring
  · dsimp[primY178,primV179,primC179]
    rw[show (4:ℕ)^(k-1)=(2^(k-1))^2 by rw[←pow_mul, Nat.mul_comm, pow_mul];norm_num]
    ring

private def primCoeff179 (r p q k:ℕ):ℕ:=
    4^(k-2)*((r-1)*(p*q))^2*r^2*((p^2+p+1)*(q^2+q+1))^2

/-- Cancel the full universal square factor, not merely the factor four,
in the third-order moment congruence for every coprime modulus. -/
theorem primitive_cubic179 (r p q k B b V:ℕ)(hr:3≤r)(hk:2≤k)(hb:2≤b)
    (hBM:B*(p*q)=carrier152 r)
    (hNe:((r^2+r+1)*(p*q)^2*B+(r-1)*(p*q)*sigmaCarrier154 r)^2≠4^k*((r-1)*(p*q))*(gamma154 r p q)^2*B)
    (hCop:b.Coprime (16*r^2))
    (h:4*((r^2+r+1)*(p*q)^2*B+(r-1)*(p*q)*sigmaCarrier154 r)^2≡
      4*(4^k*((r-1)*(p*q))*(gamma154 r p q)^2*B)+b^2*(((r-1)*(p*q))*gamma154 r p q)^2*4^k*V [MOD b*b^2]):
    let X:=primX178 r p q
    let Y:=primY178 r p q k
    X≠Y ∧ X≡Y+b^2*primCoeff179 r p q k*V [MOD b*b^2] ∧
      X≡Y [MOD b^2] ∧ b^2≤ max X Y ∧
      (X>Y → b^2∣X-Y) ∧ (Y>X → b^2∣Y-X):=by
  dsimp only
  let X:=primX178 r p q
  let Y:=primY178 r p q k
  let Q:=b^2
  let T:=16*r^2
  obtain ⟨hX,hY⟩:=primitive_identity178 r p q k B (by omega) (by omega) hBM
  rw[hX,hY] at hNe h
  have hNe':X≠Y:=by
    intro e
    change 4*r^2*X≠4*r^2*Y at hNe
    exact hNe (congrArg (fun x=>4*r^2*x) e)
  have hK:4^k=16*4^(k-2):=by
    rw[show k=k-2+2 by omega,pow_add]
    norm_num
    ring
  have hC:(((r-1)*(p*q))*gamma154 r p q)^2*4^k=T*primCoeff179 r p q k:=by
    rw[hK]
    dsimp[T,primCoeff179,gamma154]
    ring
  have hM:T*X≡T*(Y+Q*primCoeff179 r p q k*V) [MOD b*Q]:=by
    have H:=h
    -- first rearrange the coefficient to expose the common square
    have E:b^2*(((r-1)*(p*q))*gamma154 r p q)^2*4^k*V =
        T*(Q*primCoeff179 r p q k*V):=by
      calc
        _=b^2*((((r-1)*(p*q))*gamma154 r p q)^2*4^k)*V:=by ring
        _=_:=by rw[hC];dsimp[Q];ring
    rw[E] at H
    convert H using 1 <;> dsimp[T,X,Y,Q] <;> ring
  have hCmod:(b*Q).Coprime T:=by
    have E:b*Q=b^3:=by dsimp[Q];ring
    rw[E];exact hCop.pow_left 3
  have hFinal:X≡Y+Q*primCoeff179 r p q k*V [MOD b*Q]:=Nat.ModEq.cancel_left_of_coprime hCmod hM
  have hZero:Q*primCoeff179 r p q k*V≡0 [MOD Q]:=Nat.modEq_zero_iff_dvd.mpr (by
    exact ⟨primCoeff179 r p q k*V,by ring⟩)
  have hBase:X≡Y [MOD Q]:=(hFinal.of_dvd (dvd_mul_left _ _)).trans (by simpa using hZero.add_left Y)
  have hBound:Q≤ max X Y:=by
    by_contra! hContra
    exact hNe' (hBase.eq_of_lt_of_lt ((le_max_left _ _).trans_lt hContra) ((le_max_right _ _).trans_lt hContra))
  exact ⟨hNe',hFinal,hBase,hBound,
    fun hlt=> (Nat.modEq_iff_dvd' hlt.le).mp hBase.symm,
    fun hlt=> (Nat.modEq_iff_dvd' hlt.le).mp hBase⟩

/-- At every prime divisor of the common modulus, the normalized
carrier's first valuation cannot be odd unless the square factor absorbs it.
This elementary first-valuation version needs no quadratic-residue oracle. -/
theorem square_carrier_prime179 {U V C b l:ℕ}(hl:l.Prime)(hL:l∣b)
    (h:U^2≡V^2*C [MOD b^2]):
    (l∣U↔l∣V∨l∣C) ∧ (l∣C → ¬l^2∣C → l∣V) :=by
  have hLS:l^2∣b^2:=pow_dvd_pow_of_dvd hL 2
  have hLD:l∣b^2:=(dvd_pow_self l (by decide:2≠0)).trans hLS
  have hE:(l∣U↔l∣V∨l∣C):=by
    constructor
    · intro hU
      have hU2:l∣U^2:=hU.trans (dvd_pow_self U (by decide:2≠0))
      have hVC: l∣V^2*C := (h.dvd_iff hLD).mp hU2
      rcases hl.dvd_mul.mp hVC with hV|hC
      · exact Or.inl (hl.dvd_of_dvd_pow hV)
      · exact Or.inr hC
    · intro hVC
      have hR:l∣V^2*C:=by
        rcases hVC with hV|hC
        · exact dvd_mul_of_dvd_left (hV.trans (dvd_pow_self V (by decide:2≠0))) _
        · exact dvd_mul_of_dvd_right hC _
      exact hl.dvd_of_dvd_pow ((h.dvd_iff hLD).mpr hR)
  refine ⟨hE,?_⟩
  intro hC hnC
  by_contra! hnV
  have hU:l∣U:=hE.mpr (Or.inr hC)
  have hU2:l^2∣U^2:=pow_dvd_pow_of_dvd hU 2
  have hRC:l^2∣V^2*C:=(h.dvd_iff hLS).mp hU2
  have hCo:l.Coprime V:=hl.coprime_iff_not_dvd.mpr hnV
  have hCo2:(l^2).Coprime (V^2):=(hCo.pow_left 2).pow_right 2
  exact hnC (hCo2.dvd_mul_left.mp hRC)

/-- The congruence fixes the truncated valuations at every prime, at
every common depth, including when a square factor already absorbs part
of the carrier. In particular an odd carrier valuation bounds the depth. -/
theorem square_carrier_valuation179 {U V C b l:ℕ}(hl:l.Prime)
    (hU:U≠0)(hV:V≠0)(hC:C≠0)(hb:b≠0)
    (h:U^2≡V^2*C [MOD b^2]):
    let u:=U.factorization l
    let v:=V.factorization l
    let c:=C.factorization l
    let a:=b.factorization l
    min (2*u) (2*a)=min (2*v+c) (2*a) ∧
      (Odd c → 2*a≤2*v+c) ∧
      (2*v+c<2*a→ 2*u=2*v+c):=by
  dsimp only
  let u:=U.factorization l
  let v:=V.factorization l
  let c:=C.factorization l
  let a:=b.factorization l
  have E1:(U^2).factorization l=2*u:=by rw[Nat.factorization_pow,Finsupp.smul_apply];rfl
  have E2:(V^2*C).factorization l=2*v+c:=by
    rw[Nat.factorization_mul (pow_ne_zero _ hV) hC,Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply];rfl
  have E3:(b^2).factorization l=2*a:=by rw[Nat.factorization_pow,Finsupp.smul_apply];rfl
  have E:∀ d:ℕ,d≤2*a→(d≤2*u↔d≤2*v+c):=by
    intro d hd
    have HD:l^d∣b^2:= (hl.pow_dvd_iff_le_factorization (pow_ne_zero _ hb)).mpr (by omega)
    have H:=h.dvd_iff HD
    rw[hl.pow_dvd_iff_le_factorization (pow_ne_zero _ hU),hl.pow_dvd_iff_le_factorization (mul_ne_zero (pow_ne_zero _ hV) hC),E1,E2] at H
    exact H
  have E4:min (2*u) (2*a)=min (2*v+c) (2*a):=by
    apply le_antisymm
    · have h1:=min_le_left (2*u) (2*a)
      have h2:=min_le_right (2*u) (2*a)
      have h3: min (2*u) (2*a)≤2*v+c:=(E _ h2).mp h1
      exact le_min h3 h2
    · have h1:=min_le_left (2*v+c) (2*a)
      have h2:=min_le_right (2*v+c) (2*a)
      have h3:min (2*v+c) (2*a)≤2*u:=(E _ h2).mpr h1
      exact le_min h3 h2
  have E5:2*v+c<2*a→2*u=2*v+c:=by
    intro H
    rw[min_eq_left (le_of_lt H)] at E4
    omega
  refine ⟨E4,?_,E5⟩
  intro hOdd
  by_contra! hContra
  have H:=E5 hContra
  obtain ⟨z,hz⟩:=hOdd
  omega


/-- The normalized carrier restrictions no longer depend on B. The
cubic character specifies the squared predecessor residues, and every
prime valuation of the remaining nonsquare carrier is truncated at the
common depth. Odd valuation forces a bound at that prime. -/
private def PrimitiveRules179 (r p q m:ℕ):Prop :=
  let S:=m.primeFactors
  let k:=S.card
  let X:=primX178 r p q
  let Y:=primY178 r p q k
  let U:=primU179 r p q
  let V:=primV179 r p q k
  let C:=primC179 r
  (∀ a:ℕ,1≤a → (∀ t∈S,3^a∣t-1) →
    let Q:=(3^a)^2
    let c:=ternaryCount178 (3^a) S
    X≠Y ∧ X≡Y+Q*c [MOD 3*Q] ∧ X≡Y [MOD Q] ∧
      (X≡Y [MOD 3*Q]↔3∣c) ∧ Q≤ max X Y) ∧
  ∀ b:ℕ,2≤b → b.Coprime (16*r^2) → (∀ t∈S,b∣t-1) →
    X≠Y ∧ X≡Y+b^2*primCoeff179 r p q k*depthSquares178 b S [MOD b*b^2] ∧
    X≡Y [MOD b^2] ∧ b^2≤ max X Y ∧
    (X>Y→b^2∣X-Y) ∧ (Y>X→b^2∣Y-X) ∧
    ∀ l:ℕ,l.Prime →
      (l∣b → ((l∣U↔l∣V∨l∣C) ∧ (l∣C → ¬l^2∣C → l∣V))) ∧
      (let u:=U.factorization l
       let v:=V.factorization l
       let c:=C.factorization l
       let a:=b.factorization l
       min (2*u) (2*a)=min (2*v+c) (2*a) ∧
       (Odd c→2*a≤2*v+c) ∧
       (2*v+c<2*a→2*u=2*v+c))

theorem primitive_rules179 (r p q m B:ℕ)(hr:3≤r)(hp:0<p)(hq:0<q)
    (hk:3≤ m.primeFactors.card)(hr3:r%3=2)(hBM:B*(p*q)=carrier152 r)
    (hT:TernaryRules178 r p q m B)(hC:CubicRules178 r p q m B):
    PrimitiveRules179 r p q m:=by
  constructor
  · intro a ha hAll
    have H:=hT.2 a ha hAll
    exact primitive_ternary178 r p q m.primeFactors.card B a (ternaryCount178 (3^a) m.primeFactors)
      hr hr3 (by omega) ha hBM hT.1 H.2.2.1
  · intro b hb hCop hAll
    have H:=hC b hb hAll
    obtain ⟨hNe,hCubic,hB,hBound,hD1,hD2⟩:=primitive_cubic179 r p q m.primeFactors.card B b
      (depthSquares178 b m.primeFactors) hr (by omega) hb hBM hT.1 hCop H.1
    refine ⟨hNe,hCubic,hB,hBound,hD1,hD2,?_⟩
    intro l hl
    obtain ⟨hX,hY⟩:=primSquares179 r p q m.primeFactors.card
    rw[hX,hY] at hB
    have hU:primU179 r p q≠0:=by
      unfold primU179 primCarrier178
      positivity
    have hV:primV179 r p q m.primeFactors.card≠0:=by
      unfold primV179
      positivity
    have hCC:primC179 r≠0:=by
      have hR:r-1>0:=by omega
      unfold primC179 carrier152
      positivity
    exact ⟨fun hL=>square_carrier_prime179 hl hL hB,
      square_carrier_valuation179 hl hU hV hCC (by omega) hB⟩

private def depthSum181 (b:ℕ)(S:Finset ℕ):ℕ:=∑ t∈S,(t-1)/b
private def depthCross181 (b:ℕ)(S:Finset ℕ):ℕ:=(depthSum181 b S)^2-depthSquares178 b S
private def depthProduct181 (b c:ℕ)(S:Finset ℕ):ℕ:=∏ t∈S,(c+b*((t-1)/b))

private theorem depth_nonneg181 (b:ℕ)(S:Finset ℕ):depthSquares178 b S≤(depthSum181 b S)^2:=by
  induction S using Finset.induction_on with
  |empty=>simp[depthSum181,depthSquares178]
  |@insert t S ht ih=>
    rw[depthSum181,depthSquares178,Finset.sum_insert ht,Finset.sum_insert ht]
    change ((t-1)/b)^2+depthSquares178 b S≤((t-1)/b+depthSum181 b S)^2
    nlinarith only[ih,Nat.zero_le (((t-1)/b)*depthSum181 b S)]

private theorem depth_cross_insert181 (b t:ℕ)(S:Finset ℕ)(ht:t∉S):
    depthCross181 b (insert t S)=depthCross181 b S+2*((t-1)/b)*depthSum181 b S:=by
  let z:=(t-1)/b
  let X:=depthSum181 b S
  let Y:=depthSquares178 b S
  have hD:Y≤X^2:=depth_nonneg181 b S
  have hS:depthSum181 b (insert t S)=z+X:=by simp[depthSum181,Finset.sum_insert ht,z,X]
  have hQ:depthSquares178 b (insert t S)=z^2+Y:=by simp[depthSquares178,Finset.sum_insert ht,z,Y]
  rw[depthCross181,hS,hQ]
  change (z+X)^2-(z^2+Y)=X^2-Y+2*z*X
  have E:(z+X)^2=z^2+X^2+2*z*X:=by ring
  rw[E]
  omega

/-- Two scaled product expansions, valid at every base even when it is
not coprime to the auxiliary constant c. The cross sum is twice the
second symmetric sum; no division by two is involved. -/
theorem linear_product181 (b c:ℕ)(S:Finset ℕ):
    c*depthProduct181 b c S≡c^(S.card+1)+c^S.card*b*depthSum181 b S [MOD b^2] ∧
    2*c^2*depthProduct181 b c S≡
      2*c^(S.card+2)+2*c^(S.card+1)*b*depthSum181 b S+
        c^S.card*b^2*depthCross181 b S [MOD b^3] :=by
  induction S using Finset.induction_on with
  |empty=>simp[depthProduct181,depthSum181,depthCross181,depthSquares178,Nat.ModEq,pow_succ,mul_assoc]
  |@insert t S ht ih=>
    classical
    let k:=S.card
    let z:=(t-1)/b
    let X:=depthSum181 b S
    let Y:=depthCross181 b S
    let P:=depthProduct181 b c S
    have hP:depthProduct181 b c (insert t S)=(c+b*z)*P:=by simp[depthProduct181,Finset.prod_insert ht,z,P]
    have hX:depthSum181 b (insert t S)=z+X:=by simp[depthSum181,Finset.sum_insert ht,z,X]
    have hY:depthCross181 b (insert t S)=Y+2*z*X:=depth_cross_insert181 b t S ht
    rw[hP,hX,hY,Finset.card_insert_of_notMem ht]
    change c*((c+b*z)*P)≡c^(k+1+1)+c^(k+1)*b*(z+X) [MOD b^2] ∧
      2*c^2*((c+b*z)*P)≡2*c^(k+1+2)+2*c^(k+1+1)*b*(z+X)+c^(k+1)*b^2*(Y+2*z*X) [MOD b^3]
    obtain ⟨h1,h2⟩:=ih
    change c*P≡c^(k+1)+c^k*b*X [MOD b^2] at h1
    change 2*c^2*P≡2*c^(k+2)+2*c^(k+1)*b*X+c^k*b^2*Y [MOD b^3] at h2
    constructor
    · have H:=h1.mul_left (c+b*z)
      have E:(c+b*z)*(c^(k+1)+c^k*b*X)=
          c^(k+1+1)+c^(k+1)*b*(z+X)+b^2*(c^k*z*X):=by
        rw[pow_succ c (k+1),pow_succ c k];ring
      rw[E] at H
      have Z:b^2*(c^k*z*X)≡0 [MOD b^2]:=Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      have J:=Z.add_left (c^(k+1+1)+c^(k+1)*b*(z+X))
      have K:=H.trans (by simpa only[add_zero] using J)
      convert K using 1 <;> ring
    · have H:=h2.mul_left (c+b*z)
      have E:(c+b*z)*(2*c^(k+2)+2*c^(k+1)*b*X+c^k*b^2*Y)=
          2*c^(k+1+2)+2*c^(k+1+1)*b*(z+X)+c^(k+1)*b^2*(Y+2*z*X)+b^3*(c^k*z*Y):=by
        rw[show k+1+2=k+2+1 by omega,pow_succ c (k+2),pow_succ c (k+1),pow_succ c k];ring
      rw[E] at H
      have Z:b^3*(c^k*z*Y)≡0 [MOD b^3]:=Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      have J:=Z.add_left (2*c^(k+1+2)+2*c^(k+1+1)*b*(z+X)+c^(k+1)*b^2*(Y+2*z*X))
      have K:=H.trans (by simpa only[add_zero] using J)
      convert K using 1 <;> ring

private theorem product_depth181 (b:ℕ)(S:Finset ℕ)(h:∀ t∈S,2≤t∧b∣t-1):
    depthProduct181 b 1 S=pProd174 S ∧ depthProduct181 b 2 S=pPlus174 S:=by
  constructor
  · apply Finset.prod_congr rfl
    intro t ht
    obtain ⟨hT,hD⟩:=h t ht
    have E:=Nat.div_mul_cancel hD
    have F:=Nat.sub_add_cancel (show 1≤t by omega)
    nlinarith only[E,F]
  · apply Finset.prod_congr rfl
    intro t ht
    obtain ⟨hT,hD⟩:=h t ht
    have E:=Nat.div_mul_cancel hD
    have F:=Nat.sub_add_cancel (show 1≤t by omega)
    nlinarith only[E,F]

/-- Linear (rather than squared) total sigma moments. The quadratic
correction retains the cross terms, complementary to the earlier sum
of squares character. -/
theorem linear_sigma181 (b:ℕ)(S:Finset ℕ)(h:∀ t∈S,2≤t∧b∣t-1):
    2*pPlus174 S≡2^S.card*(pProd174 S+1) [MOD b^2] ∧
    8*pPlus174 S+b^2*2^S.card*depthCross181 b S≡
      2^(S.card+2)*(pProd174 S+1) [MOD b^3]:=by
  obtain ⟨hP,hG⟩:=product_depth181 b S h
  obtain ⟨h1,h2⟩:=linear_product181 b 1 S
  obtain ⟨g1,g2⟩:=linear_product181 b 2 S
  rw[hP] at h1 h2
  rw[hG] at g1 g2
  simp only[one_pow,one_mul] at h1 h2
  let k:=S.card
  let X:=depthSum181 b S
  let Y:=depthCross181 b S
  let M:=pProd174 S
  let G:=pPlus174 S
  change M≡1+b*X [MOD b^2] at h1
  change 2*M≡2*1+2*b*X+b^2*Y [MOD b^3] at h2
  change 2*G≡2^(k+1)+2^k*b*X [MOD b^2] at g1
  change 8*G≡2*2^(k+2)+2*2^(k+1)*b*X+2^k*b^2*Y [MOD b^3] at g2
  constructor
  · have H:2^k*(M+1)≡2^k*(1+b*X+1) [MOD b^2]:=(h1.add_right 1).mul_left _
    exact g1.trans (by convert H.symm using 1 <;> rw[pow_succ] <;> ring)
  · have H:=h2.mul_left (2^(k+1))
    have J:=H.add_right (2^(k+2))
    have K:=g2.add_right (b^2*2^k*Y)
    have E:8*G+b^2*2^k*Y≡2^(k+2)*(M+1) [MOD b^3]:=by
      apply K.trans
      convert J.symm using 1 <;> rw[pow_succ 2 (k+1),pow_succ 2 k] <;> ring
    exact E

private theorem depth_base181 (b c:ℕ)(S:Finset ℕ):
    depthProduct181 b c S≡c^S.card [MOD b]:=by
  induction S using Finset.induction_on with
  |empty=>simp[depthProduct181,Nat.ModEq]
  |@insert t S ht ih=>
    have hZ:b*((t-1)/b)≡0 [MOD b]:=Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have hT:c+b*((t-1)/b)≡c [MOD b]:=by simpa using hZ.add_left c
    rw[depthProduct181,Finset.prod_insert ht,Finset.card_insert_of_notMem ht,pow_succ]
    change (c+b*((t-1)/b))*depthProduct181 b c S≡c^S.card*c [MOD b]
    simpa[mul_comm] using hT.mul ih

private theorem phi_power181 (S:Finset ℕ)(b j:ℕ)(hj:j≤S.card)
    (h:∀ t∈S,b∣t-1):b^j∣pMinus174 S:=by
  have H:b^S.card∣pMinus174 S:=by
    have H:=Finset.prod_dvd_prod_of_dvd (s:=S) (fun _=>b) (fun t=>t-1) h
    simpa[pMinus174,Finset.prod_const] using H
  exact (pow_dvd_pow b hj).trans H

/-- Elimination of the totient moment at a chosen depth. -/
private theorem moment_depth181 (S:Finset ℕ)(b j A β B D γ C:ℕ)
    (hj:j≤S.card)(h:∀ t∈S,b∣t-1)
    (hPhi:A*pProd174 S=β*pMinus174 S+B)
    (hSig:γ*pPlus174 S=D*pProd174 S+C):
    A*pProd174 S≡B [MOD b^j] ∧ A*γ*pPlus174 S≡D*B+A*C [MOD b^j]:=by
  have hD:=phi_power181 S b j hj h
  have hAM:A*pProd174 S≡B [MOD b^j]:=by
    rw[hPhi]
    have H:β*pMinus174 S≡0 [MOD b^j]:=Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hD _)
    simpa using H.add_right B
  have hAZ:A*γ*pPlus174 S≡D*B+A*C [MOD b^j]:=by
    have E:A*γ*pPlus174 S=D*(A*pProd174 S)+A*C:=by
      calc
        _=A*(γ*pPlus174 S):=by ring
        _=A*(D*pProd174 S+C):=congrArg (fun x:ℕ=>A*x) hSig
        _=_:=by ring
    rw[E]
    exact (hAM.mul_left D).add_right _
  exact ⟨hAM,hAZ⟩

/-- Universal unsquared linear and quadratic-cross-term moment tests.
They apply at each common modulus of any nonempty tail. -/
theorem linear_moment181 (S:Finset ℕ)(b A β B D γ C:ℕ)(hk:1≤S.card)
    (h:∀ t∈S,2≤t∧b∣t-1)
    (hPhi:A*pProd174 S=β*pMinus174 S+B)
    (hSig:γ*pPlus174 S=D*pProd174 S+C):
    A≡B [MOD b] ∧ 2^S.card*γ≡D+C [MOD b] ∧
    (2≤S.card → 2*(D*B+A*C)≡2^S.card*γ*(A+B) [MOD b^2]) ∧
    (3≤S.card → 8*(D*B+A*C)+b^2*2^S.card*(A*γ)*depthCross181 b S≡
      2^(S.card+2)*γ*(A+B) [MOD b^3]) :=by
  obtain ⟨hP,hG⟩:=product_depth181 b S h
  have hM:pProd174 S≡1 [MOD b]:=by
    have H:=depth_base181 b 1 S;rw[hP] at H;simpa using H
  have hPlus:pPlus174 S≡2^S.card [MOD b]:=by
    have H:=depth_base181 b 2 S;rw[hG] at H;exact H
  obtain ⟨hAM,_⟩:=moment_depth181 S b 1 A β B D γ C hk (fun t ht=>(h t ht).2) hPhi hSig
  rw[pow_one] at hAM
  have hA:A≡B [MOD b]:=((by simpa using hM.mul_left A):A*pProd174 S≡A [MOD b]).symm.trans hAM
  have hDC:2^S.card*γ≡D+C [MOD b]:=by
    have E:γ*pPlus174 S≡γ*2^S.card [MOD b]:=hPlus.mul_left _
    have F:D*pProd174 S+C≡D+C [MOD b]:=by simpa using (hM.mul_left D).add_right C
    rw[←hSig] at F
    simpa[mul_comm] using E.symm.trans F
  obtain ⟨hLin,hCub⟩:=linear_sigma181 b S h
  refine ⟨hA,hDC,?_,?_⟩
  · intro hn
    obtain ⟨hAM,hAZ⟩:=moment_depth181 S b 2 A β B D γ C hn (fun t ht=>(h t ht).2) hPhi hSig
    have H1:2*(D*B+A*C)≡(A*γ)*(2*pPlus174 S) [MOD b^2]:=by
      have E:=hAZ.symm.mul_left 2
      convert E using 1 <;> ring
    have H2: (A*γ)*(2*pPlus174 S)≡(A*γ)*(2^S.card*(pProd174 S+1)) [MOD b^2]:=hLin.mul_left _
    have H3: (A*γ)*(2^S.card*(pProd174 S+1))=2^S.card*γ*(A*pProd174 S+A):=by ring
    have H4:2^S.card*γ*(A*pProd174 S+A)≡2^S.card*γ*(A+B) [MOD b^2]:=by simpa[add_comm] using (hAM.add_right A).mul_left (2^S.card*γ)
    rw[H3] at H2
    exact H1.trans (H2.trans H4)
  · intro hn
    obtain ⟨hAM,hAZ⟩:=moment_depth181 S b 3 A β B D γ C hn (fun t ht=>(h t ht).2) hPhi hSig
    let E:=b^2*2^S.card*(A*γ)*depthCross181 b S
    have H1:8*(D*B+A*C)+E≡(A*γ)*(8*pPlus174 S+b^2*2^S.card*depthCross181 b S) [MOD b^3]:=by
      have J:8*(D*B+A*C)≡(A*γ)*(8*pPlus174 S) [MOD b^3]:=by
        have K:=hAZ.symm.mul_left 8
        convert K using 1 <;> ring
      have K:=J.add_right E
      convert K using 1 <;> dsimp[E] <;> ring
    have H2:(A*γ)*(8*pPlus174 S+b^2*2^S.card*depthCross181 b S)≡
        (A*γ)*(2^(S.card+2)*(pProd174 S+1)) [MOD b^3]:=hCub.mul_left _
    have H3:(A*γ)*(2^(S.card+2)*(pProd174 S+1))=2^(S.card+2)*γ*(A*pProd174 S+A):=by ring
    have H4:2^(S.card+2)*γ*(A*pProd174 S+A)≡2^(S.card+2)*γ*(A+B) [MOD b^3]:=by
      simpa[add_comm] using (hAM.add_right A).mul_left (2^(S.card+2)*γ)
    rw[H3] at H2
    exact H1.trans (H2.trans H4)

private def LinearTail181 (S:Finset ℕ)(A β B D γ C:ℕ):Prop :=
  ∀ (U:Finset ℕ),U⊆S → 1≤(S\U).card →
    let V:=S\U
    let a:=A*pProd174 U
    let d:=D*pProd174 U
    let g:=γ*pPlus174 U
    2*(d*B+a*C)<2^V.card*g*(a+B) ∧
    ∀ b:ℕ,2≤b → (∀ t∈V,b∣t-1) →
      a≡B [MOD b] ∧ 2^V.card*g≡d+C [MOD b] ∧
      (2≤V.card → 2*(d*B+a*C)≡2^V.card*g*(a+B) [MOD b^2] ∧
        b^2∣2^V.card*g*(a+B)-2*(d*B+a*C) ∧
        b^2≤2^V.card*g*(a+B)-2*(d*B+a*C)) ∧
      (3≤V.card → 8*(d*B+a*C)+b^2*2^V.card*(a*g)*depthCross181 b V≡
        2^(V.card+2)*g*(a+B) [MOD b^3])

/-- Every proper removal leaves the same positive-gap certificate,
with coefficients updated by the three exact partial products. -/
theorem linear_tail181 (S:Finset ℕ)(A β B D γ C:ℕ)
    (h:∀ v∈S,2≤v)(hSmall:D*B+A*C<A*γ)
    (hPhi:A*pProd174 S=β*pMinus174 S+B)
    (hSig:γ*pPlus174 S=D*pProd174 S+C):
    LinearTail181 S A β B D γ C:=by
  intro U hU hCard
  dsimp only
  let V:=S\U
  let a:=A*pProd174 U
  let d:=D*pProd174 U
  let g:=γ*pPlus174 U
  let β' := β*pMinus174 U
  have hUnion:U∪V=S:=Finset.union_sdiff_of_subset hU
  have hDis:Disjoint U V:=Finset.disjoint_sdiff
  have hP:0<pProd174 U:=Finset.prod_pos (fun t ht=>by have H:=h t (hU ht);omega)
  have hG:1≤pPlus174 U:=Nat.one_le_of_lt (Finset.prod_pos (fun _ _=>by omega))
  have hProd:pProd174 S=pProd174 U*pProd174 V:=by
    calc
      _=pProd174 (U∪V):=congrArg pProd174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hMinus:pMinus174 S=pMinus174 U*pMinus174 V:=by
    calc
      _=pMinus174 (U∪V):=congrArg pMinus174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hPlus:pPlus174 S=pPlus174 U*pPlus174 V:=by
    calc
      _=pPlus174 (U∪V):=congrArg pPlus174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hPhi':a*pProd174 V=β'*pMinus174 V+B:=by
    rw[hProd,hMinus] at hPhi
    dsimp[a,β'];nlinarith only[hPhi]
  have hSig':g*pPlus174 V=d*pProd174 V+C:=by
    rw[hProd,hPlus] at hSig
    dsimp[g,d];nlinarith only[hSig]
  have hSmall':d*B+a*C<a*g:=by
    have H:=Nat.mul_lt_mul_of_pos_right hSmall hP
    have J:=Nat.mul_le_mul_left (A*γ*pProd174 U) hG
    dsimp[a,d,g]
    nlinarith only[H,J]
  have h2:2≤(2:ℕ)^V.card:=by
    have H:=Nat.pow_le_pow_right (by decide:1≤(2:ℕ)) hCard
    simpa using H
  have hGap:2*(d*B+a*C)<2^V.card*g*(a+B):=by
    have E:=Nat.mul_le_mul_right (g*a) h2
    nlinarith only[hSmall',E,Nat.zero_le (2^V.card*g*B)]
  refine ⟨hGap,?_⟩
  intro b hb hAll
  have hT:∀ t∈V,2≤t∧b∣t-1:=fun t ht=>⟨h t (Finset.mem_sdiff.mp ht).1,hAll t ht⟩
  obtain ⟨hA,hD,hLin,hCub⟩:=linear_moment181 V b a β' B d g C hCard hT hPhi' hSig'
  refine ⟨hA,hD,?_,hCub⟩
  intro hK
  have H:=hLin hK
  have hDiv: b^2∣2^V.card*g*(a+B)-2*(d*B+a*C):=(Nat.modEq_iff_dvd' hGap.le).mp H
  exact ⟨H,hDiv,Nat.le_of_dvd (Nat.sub_pos_of_lt hGap) hDiv⟩

/-- Once a common modulus is factored from each predecessor, the
eliminated totient determines the first normalized moment. At depth
three it jointly determines the linear and cross terms. -/
theorem normalized_phi181 (S:Finset ℕ)(b A β B D γ C:ℕ)
    (hb:2≤b)(hk:2≤S.card)(hAB:B<A)
    (h:∀ t∈S,2≤t∧b∣t-1)
    (hPhi:A*pProd174 S=β*pMinus174 S+B)
    (hSig:γ*pPlus174 S=D*pProd174 S+C):
    let δ:=(A-B)/b
    A*depthSum181 b S+δ≡0 [MOD b] ∧
    (3≤S.card → 2*A*depthSum181 b S+2*δ+b*A*depthCross181 b S≡0 [MOD b^2]) :=by
  dsimp only
  let δ:=(A-B)/b
  let X:=depthSum181 b S
  let Y:=depthCross181 b S
  have hb0:0<b:=by omega
  have hA: A≡B [MOD b]:=(linear_moment181 S b A β B D γ C (by omega) h hPhi hSig).1
  have hD:b∣A-B:=(Nat.modEq_iff_dvd' hAB.le).mp hA.symm
  have hδ:δ*b=A-B:=Nat.div_mul_cancel hD
  have hBA:A=B+δ*b:=by omega
  obtain ⟨hP,_⟩:=product_depth181 b S h
  obtain ⟨h1,h2⟩:=linear_product181 b 1 S
  rw[hP] at h1 h2
  simp only[one_pow,one_mul] at h1 h2
  change pProd174 S≡1+b*X [MOD b^2] at h1
  change 2*pProd174 S≡2+2*b*X+b^2*Y [MOD b^3] at h2
  constructor
  · obtain ⟨hAM,_⟩:=moment_depth181 S b 2 A β B D γ C hk (fun t ht=>(h t ht).2) hPhi hSig
    have H:A*(1+b*X)≡B [MOD b^2]:=(h1.mul_left A).symm.trans hAM
    have E:A*(1+b*X)=B+b*(A*X+δ):=by nlinarith only[hBA]
    rw[E] at H
    have J:B+b*(A*X+δ)≡B+b*0 [MOD b^2]:=by simpa using H
    have K:=Nat.ModEq.add_left_cancel' B J
    have L:b*(A*X+δ)≡b*0 [MOD b*b]:=by simpa[pow_two] using K
    exact Nat.ModEq.mul_left_cancel' hb0.ne' L
  · intro hn
    obtain ⟨hAM,_⟩:=moment_depth181 S b 3 A β B D γ C hn (fun t ht=>(h t ht).2) hPhi hSig
    have H:A*(2+2*b*X+b^2*Y)≡2*B [MOD b^3]:=by
      have E: A*(2+2*b*X+b^2*Y)≡A*(2*pProd174 S) [MOD b^3]:=(h2.mul_left A).symm
      have J: A*(2*pProd174 S)≡2*B [MOD b^3]:=by
        have K:=hAM.mul_left 2
        convert K using 1 <;> ring
      exact E.trans J
    have E:A*(2+2*b*X+b^2*Y)=2*B+b*(2*A*X+2*δ+b*A*Y):=by nlinarith only[hBA]
    rw[E] at H
    have J:2*B+b*(2*A*X+2*δ+b*A*Y)≡2*B+b*0 [MOD b^3]:=by simpa using H
    have K:=Nat.ModEq.add_left_cancel' (2*B) J
    have L:b*(2*A*X+2*δ+b*A*Y)≡b*0 [MOD b*b^2]:=by
      convert K using 1 <;> ring
    exact Nat.ModEq.mul_left_cancel' hb0.ne' L

/-- The nonzero positive linear gap determines the cross term when
divided by the square of the common modulus, at depth three. -/
theorem normalized_cross181 (S:Finset ℕ)(b A B D γ C:ℕ)(hb:2≤b)
    (hGap:2*(D*B+A*C)<2^S.card*γ*(A+B))
    (hD:b^2∣2^S.card*γ*(A+B)-2*(D*B+A*C))
    (h:8*(D*B+A*C)+b^2*2^S.card*(A*γ)*depthCross181 b S≡
      2^(S.card+2)*γ*(A+B) [MOD b^3]):
    4*((2^S.card*γ*(A+B)-2*(D*B+A*C))/b^2)≡
      2^S.card*(A*γ)*depthCross181 b S [MOD b]:=by
  let X:=D*B+A*C
  let Y:=2^S.card*γ*(A+B)
  let Lq:=(Y-2*X)/b^2
  let Q:=b^2
  let W:=2^S.card*(A*γ)*depthCross181 b S
  have hQ:0<Q:=pow_pos (by omega) _
  have hL:Lq*Q=Y-2*X:=Nat.div_mul_cancel hD
  have hY:Y=2*X+Lq*Q:=by omega
  have E:2^(S.card+2)*γ*(A+B)=8*X+Q*(4*Lq):=by
    calc
      _=4*Y:=by dsimp[Y];rw[pow_add];norm_num;ring
      _=_:=by nlinarith only[hY]
  rw[E] at h
  have H:8*X+Q*W≡8*X+Q*(4*Lq) [MOD b^3]:=by
    convert h using 1 <;> (try dsimp[X,Q,W]) <;> ring
  have J:=Nat.ModEq.add_left_cancel' (8*X) H
  have K:Q*W≡Q*(4*Lq) [MOD Q*b]:=by convert J using 1 <;> (try dsimp[Q]) <;> ring
  exact (Nat.ModEq.mul_left_cancel' hQ.ne' K).symm

private def NormalTail181 (S:Finset ℕ)(A β B D γ C:ℕ):Prop :=
  ∀ (U:Finset ℕ),U⊆S → 2≤(S\U).card →
    let V:=S\U
    let a:=A*pProd174 U
    let d:=D*pProd174 U
    let g:=γ*pPlus174 U
    ∀ b:ℕ,2≤b → (∀ t∈V,b∣t-1) →
      let δ:=(a-B)/b
      let Lq:=(2^V.card*g*(a+B)-2*(d*B+a*C))/b^2
      a*depthSum181 b V+δ≡0 [MOD b] ∧
      (3≤V.card → 2*a*depthSum181 b V+2*δ+b*a*depthCross181 b V≡0 [MOD b^2] ∧
        4*Lq≡2^V.card*(a*g)*depthCross181 b V [MOD b])

theorem normal_tail181 (S:Finset ℕ)(A β B D γ C:ℕ)
    (h:∀ v∈S,2≤v)(hAB:B<A)
    (hPhi:A*pProd174 S=β*pMinus174 S+B)
    (hSig:γ*pPlus174 S=D*pProd174 S+C)
    (hLinear:LinearTail181 S A β B D γ C):
    NormalTail181 S A β B D γ C:=by
  intro U hU hCard
  dsimp only
  intro b hb hAll
  let V:=S\U
  let a:=A*pProd174 U
  let d:=D*pProd174 U
  let g:=γ*pPlus174 U
  let β' := β*pMinus174 U
  have hUnion:U∪V=S:=Finset.union_sdiff_of_subset hU
  have hDis:Disjoint U V:=Finset.disjoint_sdiff
  have hP:0<pProd174 U:=Finset.prod_pos (fun t ht=>by have H:=h t (hU ht);omega)
  have hAB':B<a:=by
    have H:=Nat.mul_le_mul_left A (show 1≤pProd174 U by omega)
    dsimp[a];nlinarith only[H,hAB]
  have hProd:pProd174 S=pProd174 U*pProd174 V:=by
    calc
      _=pProd174 (U∪V):=congrArg pProd174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hMinus:pMinus174 S=pMinus174 U*pMinus174 V:=by
    calc
      _=pMinus174 (U∪V):=congrArg pMinus174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hPlus:pPlus174 S=pPlus174 U*pPlus174 V:=by
    calc
      _=pPlus174 (U∪V):=congrArg pPlus174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hPhi':a*pProd174 V=β'*pMinus174 V+B:=by
    rw[hProd,hMinus] at hPhi
    dsimp[a,β'];nlinarith only[hPhi]
  have hSig':g*pPlus174 V=d*pProd174 V+C:=by
    rw[hProd,hPlus] at hSig
    dsimp[g,d];nlinarith only[hSig]
  have hT:∀ t∈V,2≤t∧b∣t-1:=fun t ht=>⟨h t (Finset.mem_sdiff.mp ht).1,hAll t ht⟩
  obtain ⟨hN,hN3⟩:=normalized_phi181 V b a β' B d g C hb hCard hAB' hT hPhi' hSig'
  refine ⟨hN,?_⟩
  intro hK
  obtain ⟨hGap,hRest⟩:=hLinear U hU (by omega)
  obtain ⟨_,_,hLin,hCub⟩:=hRest b hb hAll
  exact ⟨hN3 hK,normalized_cross181 V b a B d g C hb hGap (hLin hCard).2.1 (hCub hK)⟩

/-- Uniform positivity of the linear gap in the ordered two-square
sector. This also survives arbitrary removal of cofactor primes. -/
theorem carrier_linear_small181 {r p q B:ℕ}(hr:4096≤r)(hrp:r<p)(hpq:p<q)(hBr:B<r):
    (r^2+r+1)*(p*q)^2*B+(r-1)*(p*q)*sigmaCarrier154 r <
      ((r-1)*(p*q))*gamma154 r p q:=by
  let W:=p*q
  let A:=(r-1)*W
  let D:=(r^2+r+1)*W^2
  let γ:=gamma154 r p q
  let C:=sigmaCarrier154 r
  have hW:r^2≤W:=by
    have H:=Nat.mul_le_mul (show r≤p by omega) (show r≤q by omega)
    dsimp[W];simpa[pow_two] using H
  have hG:r^2*W^2≤γ:=by
    have H:=Nat.mul_le_mul (show p^2≤p^2+p+1 by omega) (show q^2≤q^2+q+1 by omega)
    have J:=Nat.mul_le_mul_left (r^2) H
    dsimp[W,γ,gamma154]
    simpa only[mul_pow] using J
  have hg:0<γ:=by
    dsimp[γ,gamma154];positivity
  have hD:D≤2*γ:=by
    have J:r^2+r+1≤2*r^2:=by
      have H:=Nat.mul_le_mul_left r (show 2≤r by omega)
      nlinarith only[H,hr]
    have K:=Nat.mul_le_mul_right (W^2) J
    dsimp[D];nlinarith only[K,hG]
  have hA:4*r<A:=by
    have I:4*r≤r^2:=by have J:=Nat.mul_le_mul_right r (show 4≤r by omega);simpa[pow_two] using J
    have hR:r-1≥2:=by omega
    have J:=Nat.mul_le_mul_right W hR
    dsimp[A];nlinarith only[hW,I,J,hr]
  have hDB:2*(D*B)<A*γ:=by
    have I:=Nat.mul_le_mul_right B hD
    have J:=Nat.mul_lt_mul_of_pos_right hBr hg
    have K:=Nat.mul_lt_mul_of_pos_right hA hg
    nlinarith only[I,J,K]
  have hC:C<2*r^4:=(sigmaCarrier_bound156 hr).2
  have hG6:r^6≤γ:=by
    have H:=Nat.pow_le_pow_left hW 2
    have I:=Nat.mul_le_mul_left (r^2) H
    nlinarith only[I,hG]
  have hC2:2*C<γ:=by
    have H:4<r^2:=by have J:((3:ℕ)^2)≤r^2:=Nat.pow_le_pow_left (by omega) _;norm_num at J;omega
    have I:=Nat.mul_lt_mul_of_pos_right H (pow_pos (by omega:0<r) 4)
    nlinarith only[I,hC,hG6]
  have hAC:2*(A*C)<A*γ:=by
    have J:=Nat.mul_lt_mul_of_pos_left hC2 (show 0<A by omega)
    nlinarith only[J]
  change D*B+A*C<A*γ
  omega

theorem sector_linear181 {u r s p q m B:ℕ}(hr:r.Prime)(hs:s.Prime)(hrs:r≠s)
    (hp:p.Prime)(hq:q.Prime)(hrp:r<p)(hpq:p<q)(hR:4096≤r)
    (hm:1 < m)(he:∀ t∈m.primeFactors,m.factorization t=1)
    (hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m)(hab:u+6=r^2*s)
    (hPhi:(u+6).totient=u.totient+12)(hSig:σ 1 (u+6)=σ 1 u+4)
    (hBM:B*(p*q)=carrier152 r)(hBr:B<r):
    LinearTail181 m.primeFactors ((r-1)*(p*q)) (beta154 r p q) B
      ((r^2+r+1)*(p*q)^2) (gamma154 r p q) (sigmaCarrier154 r) ∧
      NormalTail181 m.primeFactors ((r-1)*(p*q)) (beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (gamma154 r p q) (sigmaCarrier154 r) :=by
  have hm0:m≠0:=by omega
  obtain ⟨hP,hS⟩:=moments154 hr hs hrs hp hq hpq.ne hcp hcq hU hab hPhi hSig hBM
  obtain ⟨hMP,hMS⟩:=squarefree_moments154 hm0 he
  have hProd:pProd174 m.primeFactors=m:=product156 hm0 he
  have hMinus:pMinus174 m.primeFactors=m.totient:=hMP.symm
  have hPlus:pPlus174 m.primeFactors=σ 1 m:=hMS.symm
  have hPhi':(r-1)*(p*q)*pProd174 m.primeFactors=beta154 r p q*pMinus174 m.primeFactors+B:=by rw[hProd,hMinus];exact hP
  have hSig':gamma154 r p q*pPlus174 m.primeFactors=(r^2+r+1)*(p*q)^2*pProd174 m.primeFactors+sigmaCarrier154 r:=by rw[hProd,hPlus];exact hS
  have hTwo:∀ t∈m.primeFactors,2≤t:=fun t ht=>(Nat.prime_of_mem_primeFactors ht).two_le
  have hL:=linear_tail181 _ _ _ _ _ _ _ hTwo (carrier_linear_small181 hR hrp hpq hBr) hPhi' hSig'
  have hAB:B<(r-1)*(p*q):=by
    have I: r≤p*q:=by
      have J:=Nat.mul_le_mul (show r≤p by omega) (show 1≤q by omega)
      simpa using J
    have J:=Nat.mul_le_mul_right (p*q) (show 1≤r-1 by omega)
    nlinarith only[hBr,I,J]
  exact ⟨hL,normal_tail181 _ _ _ _ _ _ _ hTwo hAB hPhi' hSig' hL⟩

private def zSum182 (z:ℕ→ℤ)(S:Finset ℕ):ℤ:=∑ t∈S,z t
private def zSquares182 (z:ℕ→ℤ)(S:Finset ℕ):ℤ:=∑ t∈S,(z t)^2
private def zCross182 (z:ℕ→ℤ)(S:Finset ℕ):ℤ:=(zSum182 z S)^2-zSquares182 z S
private def zProduct182 (b c:ℤ)(z:ℕ→ℤ)(S:Finset ℕ):ℤ:=∏ t∈S,(c+b*z t)

private theorem zCross_insert182 (z:ℕ→ℤ)(t:ℕ)(S:Finset ℕ)(ht:t∉S):
    zCross182 z (insert t S)=zCross182 z S+2*z t*zSum182 z S:=by
  simp only[zCross182,zSum182,zSquares182,Finset.sum_insert ht]
  ring

/-- Two integral product expansions. Signed digits are allowed, so the
same algebra handles prime predecessors and successors. -/
theorem zProduct_expand182 (b c:ℤ)(z:ℕ→ℤ)(S:Finset ℕ):
    zProduct182 b c z S≡c^S.card [ZMOD b] ∧
    c*zProduct182 b c z S≡c^(S.card+1)+c^S.card*b*zSum182 z S [ZMOD b^2] ∧
    2*c^2*zProduct182 b c z S≡
      2*c^(S.card+2)+2*c^(S.card+1)*b*zSum182 z S+
        c^S.card*b^2*zCross182 z S [ZMOD b^3] :=by
  induction S using Finset.induction_on with
  |empty=>simp[zProduct182,zSum182,zCross182,zSquares182,Int.ModEq,pow_succ,mul_assoc]
  |@insert t S ht ih=>
    classical
    let k:=S.card
    let d:=z t
    let X:=zSum182 z S
    let Y:=zCross182 z S
    let P:=zProduct182 b c z S
    have hP:zProduct182 b c z (insert t S)=(c+b*d)*P:=by simp[zProduct182,Finset.prod_insert ht,d,P]
    have hX:zSum182 z (insert t S)=d+X:=by simp[zSum182,Finset.sum_insert ht,d,X]
    have hY:zCross182 z (insert t S)=Y+2*d*X:=zCross_insert182 z t S ht
    rw[hP,hX,hY,Finset.card_insert_of_notMem ht]
    change (c+b*d)*P≡c^(k+1) [ZMOD b] ∧
      c*((c+b*d)*P)≡c^(k+1+1)+c^(k+1)*b*(d+X) [ZMOD b^2] ∧
      2*c^2*((c+b*d)*P)≡2*c^(k+1+2)+2*c^(k+1+1)*b*(d+X)+c^(k+1)*b^2*(Y+2*d*X) [ZMOD b^3]
    obtain ⟨h0,h1,h2⟩:=ih
    change P≡c^k [ZMOD b] at h0
    change c*P≡c^(k+1)+c^k*b*X [ZMOD b^2] at h1
    change 2*c^2*P≡2*c^(k+2)+2*c^(k+1)*b*X+c^k*b^2*Y [ZMOD b^3] at h2
    refine ⟨?_,?_,?_⟩
    · have hZ:b*d≡0 [ZMOD b]:=Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      have H:c+b*d≡c [ZMOD b]:=by simpa using hZ.add_left c
      simpa[pow_succ,mul_comm] using H.mul h0
    · have H:=h1.mul_left (c+b*d)
      have E:(c+b*d)*(c^(k+1)+c^k*b*X)=
          c^(k+1+1)+c^(k+1)*b*(d+X)+b^2*(c^k*d*X):=by
        rw[pow_succ c (k+1),pow_succ c k];ring
      rw[E] at H
      have Z:b^2*(c^k*d*X)≡0 [ZMOD b^2]:=Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      have J:=Z.add_left (c^(k+1+1)+c^(k+1)*b*(d+X))
      have K:=H.trans (by simpa only[add_zero] using J)
      convert K using 1 <;> ring
    · have H:=h2.mul_left (c+b*d)
      have E:(c+b*d)*(2*c^(k+2)+2*c^(k+1)*b*X+c^k*b^2*Y)=
          2*c^(k+1+2)+2*c^(k+1+1)*b*(d+X)+c^(k+1)*b^2*(Y+2*d*X)+b^3*(c^k*d*Y):=by
        rw[show k+1+2=k+2+1 by omega,pow_succ c (k+2),pow_succ c (k+1),pow_succ c k];ring
      rw[E] at H
      have Z:b^3*(c^k*d*Y)≡0 [ZMOD b^3]:=Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      have J:=Z.add_left (2*c^(k+1+2)+2*c^(k+1+1)*b*(d+X)+c^(k+1)*b^2*(Y+2*d*X))
      have K:=H.trans (by simpa only[add_zero] using J)
      convert K using 1 <;> ring

private def plusDigit182 (b t:ℕ):ℤ:= -(((t+1)/b:ℕ):ℤ)
private def sign182 (S:Finset ℕ):ℤ:=(-1)^S.card
private def plusSum182 (b:ℕ)(S:Finset ℕ):ℤ:=-zSum182 (plusDigit182 b) S
private def plusCross182 (b:ℕ)(S:Finset ℕ):ℤ:=zCross182 (plusDigit182 b) S

private theorem signed_product182 (b:ℕ)(S:Finset ℕ)
    (h:∀ t∈S,2≤t∧b∣t+1):
    zProduct182 (b:ℤ) 1 (plusDigit182 b) S=sign182 S*(pProd174 S:ℤ) ∧
    zProduct182 (b:ℤ) 2 (plusDigit182 b) S=sign182 S*(pMinus174 S:ℤ):=by
  have E:∀ t∈S,(b:ℤ)*plusDigit182 b t=-(t:ℤ)-1:=by
    intro t ht
    have H:=Nat.div_mul_cancel (h t ht).2
    have J:(((t+1)/b:ℕ):ℤ)*(b:ℤ)=(t:ℤ)+1:=by exact_mod_cast H
    change (b:ℤ)*(-(((t+1)/b:ℕ):ℤ))=-(t:ℤ)-1
    calc
      _= -((((t+1)/b:ℕ):ℤ)*(b:ℤ)):=by ring
      _=_:=by rw[J];ring
  constructor
  · have H:zProduct182 (b:ℤ) 1 (plusDigit182 b) S=∏ t∈S,(-1:ℤ)*(t:ℤ):=by
      apply Finset.prod_congr rfl
      intro t ht;rw[E t ht];ring
    rw[H,Finset.prod_mul_distrib,Finset.prod_const]
    simp[pProd174,sign182,Nat.cast_prod]
  · have H:zProduct182 (b:ℤ) 2 (plusDigit182 b) S=∏ t∈S,(-1:ℤ)*((t-1:ℕ):ℤ):=by
      apply Finset.prod_congr rfl
      intro t ht
      rw[E t ht,Nat.cast_sub (by have H:=(h t ht).1;omega:1≤t)]
      norm_num
      ring
    rw[H,Finset.prod_mul_distrib,Finset.prod_const]
    simp[pMinus174,sign182,Nat.cast_prod]

/-- Reflection at -1 exchanges the two moments. The signed totient
product has complementary linear and cross-term characters. -/
theorem reflected_moments182 (b:ℕ)(S:Finset ℕ)(h:∀ t∈S,2≤t∧b∣t+1):
    let e:=sign182 S
    let N:=e*(pProd174 S:ℤ)
    let F:=e*(pMinus174 S:ℤ)
    let X:=plusSum182 b S
    let Y:=plusCross182 b S
    N≡1 [ZMOD b] ∧ F≡2^S.card [ZMOD b] ∧
    N≡1-(b:ℤ)*X [ZMOD (b:ℤ)^2] ∧
    2*N≡2-2*(b:ℤ)*X+(b:ℤ)^2*Y [ZMOD (b:ℤ)^3] ∧
    2*F≡2^S.card*(N+1) [ZMOD (b:ℤ)^2] ∧
    8*F+(b:ℤ)^2*2^S.card*Y≡2^(S.card+2)*(N+1) [ZMOD (b:ℤ)^3]:=by
  dsimp only
  obtain ⟨hP,hF⟩:=signed_product182 b S h
  obtain ⟨h0,h1,h2⟩:=zProduct_expand182 (b:ℤ) 1 (plusDigit182 b) S
  obtain ⟨g0,g1,g2⟩:=zProduct_expand182 (b:ℤ) 2 (plusDigit182 b) S
  rw[hP] at h0 h1 h2
  rw[hF] at g0 g1 g2
  simp only[one_pow,one_mul] at h0 h1 h2
  let k:=S.card
  let B:= (b:ℤ)
  let N:=sign182 S*(pProd174 S:ℤ)
  let F:=sign182 S*(pMinus174 S:ℤ)
  let X:=zSum182 (plusDigit182 b) S
  let Y:=plusCross182 b S
  change N≡1 [ZMOD B] at h0
  change F≡2^k [ZMOD B] at g0
  change N≡1+B*X [ZMOD B^2] at h1
  change 2*N≡2+2*B*X+B^2*Y [ZMOD B^3] at h2
  change 2*F≡2^(k+1)+2^k*B*X [ZMOD B^2] at g1
  change 8*F≡2*2^(k+2)+2*2^(k+1)*B*X+2^k*B^2*Y [ZMOD B^3] at g2
  refine ⟨h0,g0,?_,?_,?_,?_⟩
  · convert h1 using 1 <;> dsimp[plusSum182,X] <;> ring
  · convert h2 using 1 <;> dsimp[plusSum182,X] <;> ring
  · have H:2^k*(N+1)≡2^k*(1+B*X+1) [ZMOD B^2]:=(h1.add_right 1).mul_left _
    exact g1.trans (by convert H.symm using 1 <;> rw[pow_succ] <;> ring)
  · have H:=h2.mul_left (2^(k+1))
    have J:=H.add_right (2^(k+2))
    have K:=g2.add_right (B^2*2^k*Y)
    have E:8*F+B^2*2^k*Y≡2^(k+2)*(N+1) [ZMOD B^3]:=by
      apply K.trans
      convert J.symm using 1 <;> rw[pow_succ 2 (k+1),pow_succ 2 k] <;> ring
    exact E

private theorem plus_power182 (S:Finset ℕ)(b j:ℕ)(hj:j≤S.card)
    (h:∀ t∈S,b∣t+1):b^j∣pPlus174 S:=by
  have H:b^S.card∣pPlus174 S:=by
    have H:=Finset.prod_dvd_prod_of_dvd (s:=S) (fun _=>b) (fun t=>t+1) h
    simpa[pPlus174,Finset.prod_const] using H
  exact (pow_dvd_pow b hj).trans H

/-- Eliminate the sigma moment instead of the totient moment at a
common successor depth. The signs record the parity of the tail. -/
theorem reflect_eliminate182 (S:Finset ℕ)(b j A β B D γ C:ℕ)
    (hj:j≤S.card)(h:∀ t∈S,b∣t+1)
    (hPhi:A*pProd174 S=β*pMinus174 S+B)
    (hSig:γ*pPlus174 S=D*pProd174 S+C):
    let e:=sign182 S
    (D:ℤ)*(e*(pProd174 S:ℤ))≡-e*(C:ℤ) [ZMOD (b:ℤ)^j] ∧
    (D:ℤ)*β*(e*(pMinus174 S:ℤ))≡-e*((D:ℤ)*B+(A:ℤ)*C) [ZMOD (b:ℤ)^j]:=by
  dsimp only
  let e:=sign182 S
  let M:ℤ:=pProd174 S
  let F:ℤ:=pMinus174 S
  let G:ℤ:=pPlus174 S
  let modulus:ℤ:=(b:ℤ)^j
  have hPhi':(A:ℤ)*M=(β:ℤ)*F+B:=by dsimp[M,F];exact_mod_cast hPhi
  have hSig':(γ:ℤ)*G=(D:ℤ)*M+C:=by dsimp[M,G];exact_mod_cast hSig
  have hDiv:modulus∣G:=by dsimp[modulus,G];exact_mod_cast plus_power182 S b j hj h
  have hZero:G≡0 [ZMOD modulus]:=Int.modEq_zero_iff_dvd.mpr hDiv
  have hDN: (D:ℤ)*M+C≡0 [ZMOD modulus]:=by
    rw[←hSig'];simpa using hZero.mul_left (γ:ℤ)
  have hD:(D:ℤ)*M≡-(C:ℤ) [ZMOD modulus]:=by
    have E:=hDN.add_right (-(C:ℤ))
    convert E using 1 <;> ring
  have hDe:(D:ℤ)*(e*M)≡-e*(C:ℤ) [ZMOD modulus]:=by
    have E:=hD.mul_left e
    convert E using 1 <;> ring
  have hF:(D:ℤ)*β*(e*F)= (A:ℤ)*((D:ℤ)*(e*M))-e*(D:ℤ)*B:=by
    have E:=congrArg (fun x:ℤ=>e*(D:ℤ)*x) hPhi'
    nlinarith only[E]
  have hFe:(D:ℤ)*β*(e*F)≡-e*((D:ℤ)*B+(A:ℤ)*C) [ZMOD modulus]:=by
    rw[hF]
    have E:=(hDe.mul_left (A:ℤ)).sub_right (e*(D:ℤ)*B)
    convert E using 1 <;> ring
  exact ⟨hDe,hFe⟩

private def reflectGap182 (S:Finset ℕ)(A β B D C:ℕ):ℤ:=
    2^S.card*(β:ℤ)*((D:ℤ)-sign182 S*C)+2*sign182 S*((D:ℤ)*B+(A:ℤ)*C)

/-- First, second, and third order reflected moment conditions. The
positive integral gap will later be divided by b². -/
theorem reflect_constraints182 (S:Finset ℕ)(b A β B D γ C:ℕ)(hk:1≤S.card)
    (h:∀ t∈S,2≤t∧b∣t+1)
    (hPhi:A*pProd174 S=β*pMinus174 S+B)
    (hSig:γ*pPlus174 S=D*pProd174 S+C):
    let e:=sign182 S
    let X:=plusSum182 b S
    let Y:=plusCross182 b S
    let L:=reflectGap182 S A β B D C
    (D:ℤ)+e*C≡0 [ZMOD b] ∧ 2^S.card*(D:ℤ)*β+e*((D:ℤ)*B+(A:ℤ)*C)≡0 [ZMOD b] ∧
    (2≤S.card → (D:ℤ)+e*C≡(b:ℤ)*D*X [ZMOD (b:ℤ)^2] ∧ L≡0 [ZMOD (b:ℤ)^2]) ∧
    (3≤S.card → 2*((D:ℤ)+e*C)+(b:ℤ)^2*D*Y≡2*(b:ℤ)*D*X [ZMOD (b:ℤ)^3] ∧
      4*L≡(b:ℤ)^2*2^S.card*(β:ℤ)*D*Y [ZMOD (b:ℤ)^3]):=by
  dsimp only
  let e:=sign182 S
  let N:=e*(pProd174 S:ℤ)
  let F:=e*(pMinus174 S:ℤ)
  let X:=plusSum182 b S
  let Y:=plusCross182 b S
  let L:=reflectGap182 S A β B D C
  let Q:=((D:ℤ)*B+(A:ℤ)*C)
  let bb:ℤ:=b
  obtain ⟨hN,hF,hN2,hN3,hF2,hF3⟩:=reflected_moments182 b S h
  change N≡1 [ZMOD bb] at hN
  change F≡2^S.card [ZMOD bb] at hF
  change N≡1-bb*X [ZMOD bb^2] at hN2
  change 2*N≡2-2*bb*X+bb^2*Y [ZMOD bb^3] at hN3
  change 2*F≡2^S.card*(N+1) [ZMOD bb^2] at hF2
  change 8*F+bb^2*2^S.card*Y≡2^(S.card+2)*(N+1) [ZMOD bb^3] at hF3
  obtain ⟨hElN,hElF⟩:=reflect_eliminate182 S b 1 A β B D γ C hk (fun t ht=>(h t ht).2) hPhi hSig
  change (D:ℤ)*N≡-e*C [ZMOD bb^1] at hElN
  change (D:ℤ)*β*F≡-e*Q [ZMOD bb^1] at hElF
  rw[pow_one] at hElN hElF
  have eN:(D:ℤ)≡-e*C [ZMOD bb]:=by
    have H:=((hN.mul_left (D:ℤ)).symm.trans hElN)
    simpa using H
  have eF:2^S.card*(D:ℤ)*β≡-e*Q [ZMOD bb]:=by
    have H:=(hF.mul_left ((D:ℤ)*β)).symm.trans hElF
    convert H using 1 <;> ring
  refine ⟨?_,?_,?_,?_⟩
  · have H:=eN.add_right (e*(C:ℤ))
    convert H using 1 <;> ring
  · have H:=eF.add_right (e*Q)
    convert H using 1 <;> dsimp[Q] <;> ring
  · intro hn
    obtain ⟨hEN,hEF⟩:=reflect_eliminate182 S b 2 A β B D γ C hn (fun t ht=>(h t ht).2) hPhi hSig
    change (D:ℤ)*N≡-e*C [ZMOD bb^2] at hEN
    change (D:ℤ)*β*F≡-e*Q [ZMOD bb^2] at hEF
    constructor
    · have H:=(hN2.mul_left (D:ℤ)).symm.trans hEN
      have J:=H.add_right (bb*(D:ℤ)*X+e*C)
      convert J using 1 <;> ring
    · have H:(D:ℤ)*β*(2*F)≡-2*e*Q [ZMOD bb^2]:=by
        have J:=hEF.mul_left 2
        convert J using 1 <;> ring
      have J: (D:ℤ)*β*(2*F)≡(D:ℤ)*β*(2^S.card*(N+1)) [ZMOD bb^2]:=hF2.mul_left _
      have K: (D:ℤ)*β*(2^S.card*(N+1))≡2^S.card*(β:ℤ)*(D-e*C) [ZMOD bb^2]:=by
        have J:=(hEN.add_right (D:ℤ)).mul_left (2^S.card*(β:ℤ))
        convert J using 1 <;> ring
      have Z:2^S.card*(β:ℤ)*(D-e*C)≡-2*e*Q [ZMOD bb^2]:=(J.trans K).symm.trans H
      have T:=Z.add_right (2*e*Q)
      convert T using 1 <;> (try dsimp[L,reflectGap182,Q,e]) <;> ring
  · intro hn
    obtain ⟨hEN,hEF⟩:=reflect_eliminate182 S b 3 A β B D γ C hn (fun t ht=>(h t ht).2) hPhi hSig
    change (D:ℤ)*N≡-e*C [ZMOD bb^3] at hEN
    change (D:ℤ)*β*F≡-e*Q [ZMOD bb^3] at hEF
    constructor
    · have H:2*(D:ℤ)-2*bb*(D:ℤ)*X+bb^2*(D:ℤ)*Y≡-2*e*C [ZMOD bb^3]:=by
        have J:=hN3.mul_left (D:ℤ)
        have K:=hEN.mul_left 2
        have Z:(D:ℤ)*(2*N)≡-2*e*C [ZMOD bb^3]:=by convert K using 1 <;> ring
        convert J.symm.trans Z using 1 <;> ring
      have J:=H.add_right (2*bb*(D:ℤ)*X+2*e*C)
      convert J using 1 <;> ring
    · let W:=bb^2*2^S.card*(β:ℤ)*D*Y
      have H: (D:ℤ)*β*(8*F+bb^2*2^S.card*Y)≡-8*e*Q+W [ZMOD bb^3]:=by
        have J: (D:ℤ)*β*(8*F)≡-8*e*Q [ZMOD bb^3]:=by
          have K:=hEF.mul_left 8
          convert K using 1 <;> ring
        have K:=J.add_right W
        convert K using 1 <;> (try dsimp[W]) <;> ring
      have J: (D:ℤ)*β*(8*F+bb^2*2^S.card*Y)≡(D:ℤ)*β*(2^(S.card+2)*(N+1)) [ZMOD bb^3]:=hF3.mul_left _
      have K: (D:ℤ)*β*(2^(S.card+2)*(N+1))≡2^(S.card+2)*(β:ℤ)*(D-e*C) [ZMOD bb^3]:=by
        have J:=(hEN.add_right (D:ℤ)).mul_left (2^(S.card+2)*(β:ℤ))
        convert J using 1 <;> ring
      have Z:2^(S.card+2)*(β:ℤ)*(D-e*C)≡-8*e*Q+W [ZMOD bb^3]:=(J.trans K).symm.trans H
      have T:=Z.add_right (8*e*Q)
      have V:4*L≡W [ZMOD bb^3]:=by
        convert T using 1 <;> (try dsimp[L,reflectGap182,Q,e]) <;> (try rw[pow_add]) <;> norm_num <;> ring
      exact V

/-- Uniform positivity for either parity of a nonempty reflected tail.
The two sufficient inequalities survive arbitrary prefix removal. -/
theorem reflect_positive182 (S:Finset ℕ)(A β B D C:ℕ)
    (hk:1≤S.card)(hβ:0<β)(hDC:C<D)(hX:D*B+A*C<β*D):
    0<(D:ℤ)+sign182 S*C ∧ 0<reflectGap182 S A β B D C:=by
  have hβ':(0:ℤ)<β:=by exact_mod_cast hβ
  have hDC':(C:ℤ)<D:=by exact_mod_cast hDC
  have hX':(D:ℤ)*B+(A:ℤ)*C<(β:ℤ)*D:=by exact_mod_cast hX
  have h2: (2:ℤ)≤2^S.card:=by
    have H:2≤(2:ℕ)^S.card:=by simpa using Nat.pow_le_pow_right (by decide:1≤(2:ℕ)) hk
    exact_mod_cast H
  rcases Nat.even_or_odd S.card with hE|hO
  · have hS:sign182 S=1:=hE.neg_one_pow
    rw[reflectGap182,hS]
    constructor
    · nlinarith only[hDC',Int.natCast_nonneg C]
    · have hP:0<(2:ℤ)^S.card*β*((D:ℤ)-C):=mul_pos (mul_pos (pow_pos (by decide) _) hβ') (sub_pos.mpr hDC')
      have hN:0≤(D:ℤ)*B+(A:ℤ)*C:=by positivity
      nlinarith only[hP,hN]
  · have hS:sign182 S=-1:=hO.neg_one_pow
    rw[reflectGap182,hS]
    constructor
    · linarith
    · have hP:2*((β:ℤ)*D)≤2^S.card*((β:ℤ)*D):=mul_le_mul_of_nonneg_right h2 (by positivity)
      have hC:0≤2^S.card*(β:ℤ)*C:=by positivity
      nlinarith only[hP,hC,hX']

/-- Divide the first successor residual by b and the strictly positive
reflected gap by b². This gives exact normalized linear and cross
conditions, without assuming the common modulus is coprime to a
normalizing coefficient. -/
theorem reflected_normal182 (S:Finset ℕ)(b A β B D γ C:ℕ)
    (hb:2≤b)(hk:2≤S.card)(hβ:0<β)(hDC:C<D)(hX:D*B+A*C<β*D)
    (h:∀ t∈S,2≤t∧b∣t+1)
    (hPhi:A*pProd174 S=β*pMinus174 S+B)
    (hSig:γ*pPlus174 S=D*pProd174 S+C):
    let e:=sign182 S
    let X:=plusSum182 b S
    let Y:=plusCross182 b S
    let L:=reflectGap182 S A β B D C
    (b:ℤ)^2≤L ∧ ∃ δ Lq:ℤ,0<δ ∧ 0<Lq ∧
      (D:ℤ)+e*C=(b:ℤ)*δ ∧ L=(b:ℤ)^2*Lq ∧
      (D:ℤ)*X≡δ [ZMOD b] ∧
      (3≤S.card → 2*(D:ℤ)*X≡2*δ+(b:ℤ)*D*Y [ZMOD (b:ℤ)^2] ∧
        4*Lq≡2^S.card*(β:ℤ)*D*Y [ZMOD b]):=by
  dsimp only
  let e:=sign182 S
  let X:=plusSum182 b S
  let Y:=plusCross182 b S
  let L:=reflectGap182 S A β B D C
  let bb:ℤ:=b
  have hb':0<bb:=by dsimp[bb];exact_mod_cast (show 0<b by omega)
  obtain ⟨hdPos,hLPos⟩:=reflect_positive182 S A β B D C (by omega) hβ hDC hX
  obtain ⟨h1,_,h2,h3⟩:=reflect_constraints182 S b A β B D γ C (by omega) h hPhi hSig
  obtain ⟨δ,hδ⟩:=Int.modEq_zero_iff_dvd.mp h1
  obtain ⟨hD,hL⟩:=h2 hk
  obtain ⟨Lq,hLq⟩:=Int.modEq_zero_iff_dvd.mp hL
  change (D:ℤ)+e*C=bb*δ at hδ
  change L=bb^2*Lq at hLq
  have hδpos:0<δ:=by
    by_contra! hContra
    have H:=mul_nonpos_of_nonneg_of_nonpos hb'.le hContra
    change 0<(D:ℤ)+e*C at hdPos
    linarith only[H,hdPos,hδ]
  have hLqpos:0<Lq:=by
    by_contra! hContra
    have H:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg bb) hContra
    change 0<L at hLPos
    linarith only[H,hLPos,hLq]
  have hBound:bb^2≤L:=by
    rw[hLq]
    have H:=mul_le_mul_of_nonneg_left (show (1:ℤ)≤Lq by omega) (sq_nonneg bb)
    simpa using H
  change (D:ℤ)+e*C≡bb*D*X [ZMOD bb^2] at hD
  rw[hδ] at hD
  have hFirst:bb*((D:ℤ)*X)≡bb*δ [ZMOD bb*bb]:=by
    convert hD.symm using 1 <;> ring
  refine ⟨hBound,δ,Lq,hδpos,hLqpos,hδ,hLq,Int.ModEq.mul_left_cancel' hb'.ne' hFirst,?_⟩
  intro hn
  obtain ⟨hI,hJ⟩:=h3 hn
  change 2*((D:ℤ)+e*C)+bb^2*D*Y≡2*bb*D*X [ZMOD bb^3] at hI
  rw[hδ] at hI
  have U:bb*(2*(D:ℤ)*X)≡bb*(2*δ+bb*D*Y) [ZMOD bb*bb^2]:=by
    convert hI.symm using 1 <;> ring
  change 4*L≡bb^2*2^S.card*(β:ℤ)*D*Y [ZMOD bb^3] at hJ
  rw[hLq] at hJ
  have W:bb^2*(4*Lq)≡bb^2*(2^S.card*(β:ℤ)*D*Y) [ZMOD bb^2*bb]:=by
    convert hJ using 1 <;> ring
  exact ⟨Int.ModEq.mul_left_cancel' hb'.ne' U,Int.ModEq.mul_left_cancel' (pow_ne_zero _ hb'.ne') W⟩

private def ReflectedTail182 (S:Finset ℕ)(A β B D γ C:ℕ):Prop :=
  ∀ (U:Finset ℕ),U⊆S → 1≤(S\U).card →
    let V:=S\U
    let a:=A*pProd174 U
    let f:=β*pMinus174 U
    let d:=D*pProd174 U
    let e:=sign182 V
    let L:=reflectGap182 V a f B d C
    0<(d:ℤ)+e*C ∧ 0<L ∧
    ∀ b:ℕ,2≤b → (∀ t∈V,b∣t+1) →
      let X:=plusSum182 b V
      let Y:=plusCross182 b V
      (d:ℤ)+e*C≡0 [ZMOD b] ∧
      2^V.card*(d:ℤ)*f+e*((d:ℤ)*B+(a:ℤ)*C)≡0 [ZMOD b] ∧
      (2≤V.card → (b:ℤ)^2≤L ∧ ∃ δ Lq:ℤ,0<δ ∧ 0<Lq ∧
        (d:ℤ)+e*C=(b:ℤ)*δ ∧ L=(b:ℤ)^2*Lq ∧
        (d:ℤ)*X≡δ [ZMOD b] ∧
        (3≤V.card → 2*(d:ℤ)*X≡2*δ+(b:ℤ)*d*Y [ZMOD (b:ℤ)^2] ∧
          4*Lq≡2^V.card*(f:ℤ)*d*Y [ZMOD b]))

theorem reflected_tail182 (S:Finset ℕ)(A β B D γ C:ℕ)
    (h:∀ v∈S,2≤v)(hβ:0<β)(hDC:C<D)(hX:D*B+A*C<β*D)
    (hPhi:A*pProd174 S=β*pMinus174 S+B)
    (hSig:γ*pPlus174 S=D*pProd174 S+C):
    ReflectedTail182 S A β B D γ C:=by
  intro U hU hCard
  dsimp only
  let V:=S\U
  let a:=A*pProd174 U
  let d:=D*pProd174 U
  let g:=γ*pPlus174 U
  let f:=β*pMinus174 U
  have hUnion:U∪V=S:=Finset.union_sdiff_of_subset hU
  have hDis:Disjoint U V:=Finset.disjoint_sdiff
  have hP:0<pProd174 U:=Finset.prod_pos (fun t ht=>by have H:=h t (hU ht);omega)
  have hF:0<pMinus174 U:=Finset.prod_pos (fun t ht=>by have H:=h t (hU ht);omega)
  have hf:0<f:=Nat.mul_pos hβ hF
  have hd:C<d:=by
    have H:=Nat.mul_le_mul_left D (show 1≤pProd174 U by omega)
    dsimp[d];nlinarith only[H,hDC]
  have hSmall:d*B+a*C<f*d:=by
    have H:=Nat.mul_lt_mul_of_pos_right hX hP
    have J:=Nat.mul_le_mul_left (β*D*pProd174 U) (show 1≤pMinus174 U by omega)
    dsimp[a,d,f]
    nlinarith only[H,J]
  have hProd:pProd174 S=pProd174 U*pProd174 V:=by
    calc
      _=pProd174 (U∪V):=congrArg pProd174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hMinus:pMinus174 S=pMinus174 U*pMinus174 V:=by
    calc
      _=pMinus174 (U∪V):=congrArg pMinus174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hPlus:pPlus174 S=pPlus174 U*pPlus174 V:=by
    calc
      _=pPlus174 (U∪V):=congrArg pPlus174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hPhi':a*pProd174 V=f*pMinus174 V+B:=by
    rw[hProd,hMinus] at hPhi
    dsimp[a,f];nlinarith only[hPhi]
  have hSig':g*pPlus174 V=d*pProd174 V+C:=by
    rw[hProd,hPlus] at hSig
    dsimp[g,d];nlinarith only[hSig]
  obtain ⟨hdPos,hLPos⟩:=reflect_positive182 V a f B d C hCard hf hd hSmall
  refine ⟨hdPos,hLPos,?_⟩
  intro b hb hAll
  have hT:∀ t∈V,2≤t∧b∣t+1:=fun t ht=>⟨h t (Finset.mem_sdiff.mp ht).1,hAll t ht⟩
  obtain ⟨h1,h2,_,_⟩:=reflect_constraints182 V b a f B d g C hCard hT hPhi' hSig'
  exact ⟨h1,h2,fun hn=>reflected_normal182 V b a f B d g C hb hn hf hd hSmall hT hPhi' hSig'⟩

/-- Both parity gaps on the successor side are positive in the ordered
carrier sector. The proof uses the strict totient slope and the small
fixed carrier offsets, not any bound on the number of cofactor primes. -/
theorem carrier_reflect_small182 {r p q m B:ℕ}(hr:4096≤r)(hrp:r<p)(hpq:p<q)
    (hm:1 < m)(hBr:B<r)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B):
    0<beta154 r p q ∧ sigmaCarrier154 r < (r^2+r+1)*(p*q)^2 ∧
      (r^2+r+1)*(p*q)^2*B+(r-1)*(p*q)*sigmaCarrier154 r <
        beta154 r p q*((r^2+r+1)*(p*q)^2):=by
  let W:=p*q
  let A:=(r-1)*W
  let D:=(r^2+r+1)*W^2
  let β:=beta154 r p q
  let C:=sigmaCarrier154 r
  have hW:r^2≤W:=by
    have H:=Nat.mul_le_mul (show r≤p by omega) (show r≤q by omega)
    dsimp[W];simpa[pow_two] using H
  have hBeta:2*r≤β:=by
    have J:2≤(p-1)*(q-1):=by
      have K:=Nat.mul_le_mul (show 2≤p-1 by omega) (show 1≤q-1 by omega)
      simpa using K
    have I:=Nat.mul_le_mul_left r J
    dsimp[β,beta154]
    nlinarith only[I]
  have hβ:0<β:=by omega
  have hAβ:A<β:=by
    have hT:=Nat.totient_lt m hm
    have I:=Nat.mul_le_mul_left β (show m.totient+1≤ m by omega)
    change A*m=β*m.totient+B at hPhi
    have J:A*m<β*m:=by nlinarith only[I,hPhi,hBeta,hBr]
    exact Nat.lt_of_mul_lt_mul_right J
  have hD6:r^6≤D:=by
    have H:=Nat.pow_le_pow_left hW 2
    have I:=Nat.mul_le_mul_left (r^2) H
    have J:=Nat.mul_le_mul_right (W^2) (show r^2≤r^2+r+1 by omega)
    dsimp[D];nlinarith only[I,J]
  have hD:0<D:=by
    have H:0<r^6:=pow_pos (by omega) _
    omega
  have hC:C<2*r^4:=(sigmaCarrier_bound156 hr).2
  have hC2:2*C<D:=by
    have H:4<r^2:=by have J:((3:ℕ)^2)≤r^2:=Nat.pow_le_pow_left (by omega) _;norm_num at J;omega
    have I:=Nat.mul_lt_mul_of_pos_right H (pow_pos (by omega:0<r) 4)
    nlinarith only[I,hC,hD6]
  have hA:0<A:=by
    have hW0:0<W:=by have H:0<r^2:=pow_pos (by omega) _;omega
    exact Nat.mul_pos (by omega) hW0
  have hDB:2*(D*B)<β*D:=by
    have I:=Nat.mul_lt_mul_of_pos_right (show 2*B<β by omega) hD
    nlinarith only[I]
  have hAC:2*(A*C)<β*D:=by
    have I:=Nat.mul_lt_mul_of_pos_left hC2 hA
    have J:=Nat.mul_lt_mul_of_pos_right hAβ hD
    nlinarith only[I,J]
  change 0<β ∧ C<D ∧ D*B+A*C<β*D
  exact ⟨hβ,by omega,by omega⟩

theorem sector_reflect182 {u r s p q m B:ℕ}(hr:r.Prime)(hs:s.Prime)(hrs:r≠s)
    (hp:p.Prime)(hq:q.Prime)(hrp:r<p)(hpq:p<q)(hR:4096≤r)
    (hm:1 < m)(he:∀ t∈m.primeFactors,m.factorization t=1)
    (hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m)(hab:u+6=r^2*s)
    (hPhi:(u+6).totient=u.totient+12)(hSig:σ 1 (u+6)=σ 1 u+4)
    (hBM:B*(p*q)=carrier152 r)(hBr:B<r):
    ReflectedTail182 m.primeFactors ((r-1)*(p*q)) (beta154 r p q) B
      ((r^2+r+1)*(p*q)^2) (gamma154 r p q) (sigmaCarrier154 r) :=by
  have hm0:m≠0:=by omega
  obtain ⟨hP,hS⟩:=moments154 hr hs hrs hp hq hpq.ne hcp hcq hU hab hPhi hSig hBM
  obtain ⟨hMP,hMS⟩:=squarefree_moments154 hm0 he
  have hProd:pProd174 m.primeFactors=m:=product156 hm0 he
  have hMinus:pMinus174 m.primeFactors=m.totient:=hMP.symm
  have hPlus:pPlus174 m.primeFactors=σ 1 m:=hMS.symm
  have hPhi':(r-1)*(p*q)*pProd174 m.primeFactors=beta154 r p q*pMinus174 m.primeFactors+B:=by rw[hProd,hMinus];exact hP
  have hSig':gamma154 r p q*pPlus174 m.primeFactors=(r^2+r+1)*(p*q)^2*pProd174 m.primeFactors+sigmaCarrier154 r:=by rw[hProd,hPlus];exact hS
  have hTwo:∀ t∈m.primeFactors,2≤t:=fun t ht=>(Nat.prime_of_mem_primeFactors ht).two_le
  obtain ⟨hβ,hD,hX⟩:=carrier_reflect_small182 hR hrp hpq hm hBr hP
  exact reflected_tail182 _ _ _ _ _ _ _ hTwo hβ hD hX hPhi' hSig'


private def L184 (r p q:ℕ):ℕ:=r*(r-1)*((p^2+p+1)*(q^2+q+1))
private def R184 (r p q:ℕ):ℕ:=(r^2+r+1)*(p*q)*((p-1)*(q-1))

/-- Eliminate m, B and the universal r factor from the cofactor moments. -/
theorem cross_identity184 (r p q B M F G:ℕ)(hr:1≤r)
    (hBM:B*(p*q)=carrier152 r)
    (hPhi:(r-1)*(p*q)*M=beta154 r p q*F+B)
    (hSig:gamma154 r p q*G=(r^2+r+1)*(p*q)^2*M+sigmaCarrier154 r):
    L184 r p q*G=R184 r p q*F+2*primCarrier178 r:=by
  let W:=p*q
  let D:=r^2+r+1
  let C:=primCarrier178 r
  have hK:(r-1)*sigmaCarrier154 r+D*carrier152 r=2*r*C:=by
    dsimp[D,C,carrier152,sigmaCarrier154,primCarrier178]
    zify[hr]
    ring
  have hI:(r-1)*(gamma154 r p q*G)=D*W*beta154 r p q*F+2*r*C:=by
    have I:=congrArg (fun x:ℕ=>D*W*x) hPhi
    have J:=congrArg (fun x:ℕ=>(r-1)*x) hSig
    have K:=congrArg (fun x:ℕ=>D*x) hBM
    change D*W*((r-1)*W*M)=D*W*(beta154 r p q*F+B) at I
    change (r-1)*(gamma154 r p q*G)=(r-1)*(D*W^2*M+sigmaCarrier154 r) at J
    change D*(B*W)=D*carrier152 r at K
    nlinarith only[I,J,K,hK]
  have E:r*(L184 r p q*G)=r*(R184 r p q*F+2*C):=by
    dsimp[L184,R184,W,D,beta154,gamma154] at hI ⊢
    nlinarith only[hI]
  exact Nat.eq_of_mul_eq_mul_left (by omega:0 < r) E

/-- The cubic and quartic carriers have no common prime above their base. -/
theorem carrier_disjoint184 {r t:ℕ}(hr:5≤r)(ho:Odd r)(ht:t.Prime)(hrt:r<t)
    (hF:t∣carrier152 r):¬t∣primCarrier178 r:=by
  intro hG
  have hId:primCarrier178 r+r*(r+5)=(r+1)*carrier152 r:=by
    unfold primCarrier178 carrier152
    zify[show 1≤r by omega]
    ring
  have H:t∣primCarrier178 r+r*(r+5):=by rw[hId];exact dvd_mul_of_dvd_right hF _
  have J:=Nat.dvd_sub H hG
  rw[Nat.add_sub_cancel_left] at J
  have hR:¬t∣r:=by intro h;have I:=Nat.le_of_dvd (by omega:0 < r) h;omega
  have ht5:t∣r+5:=(ht.dvd_mul.mp J).resolve_left hR
  have hEven:r+5=2*((r+5)/2):=by
    have E:=Nat.odd_iff.mp ho
    omega
  rw[hEven] at ht5
  rcases ht.dvd_mul.mp ht5 with K|K
  · have I:=Nat.le_of_dvd (by decide:0 < 2) K
    omega
  · have I:=Nat.le_of_dvd (by omega:0 < (r+5)/2) K
    omega

theorem carrier_base184 {r:ℕ}(hr:r.Prime)(hR:6 < r):¬r∣primCarrier178 r:=by
  intro hG
  have I:primCarrier178 r=r*(r^3+4*r+7)+6:=by unfold primCarrier178;ring
  rw[I] at hG
  have J:=Nat.dvd_sub hG (dvd_mul_right r (r^3+4*r+7))
  rw[Nat.add_sub_cancel_left] at J
  exact (not_le_of_gt hR) (Nat.le_of_dvd (by decide:0 < 6) J)

theorem twice_carrier184 {r t:ℕ}(ht:t.Prime)(hT:2 < t)(hG:¬t∣primCarrier178 r):¬t∣2*primCarrier178 r:=by
  intro H
  rcases ht.dvd_mul.mp H with H|H
  · exact (not_le_of_gt hT) (Nat.le_of_dvd (by decide:0 < 2) H)
  · exact hG H

theorem cross_forbidden184 {r p q B F G:ℕ}(hr:r.Prime)(hp:p.Prime)(hq:q.Prime)
    (hR:6 < r)(ho:Odd r)(hrp:r<p)(hpq:p<q)
    (hBM:B*(p*q)=carrier152 r)
    (hEq:L184 r p q*G=R184 r p q*F+2*primCarrier178 r):
    (¬r∣R184 r p q*F) ∧ (¬p∣L184 r p q*G) ∧ (¬q∣L184 r p q*G):=by
  have hP:p∣carrier152 r:=by rw[←hBM];exact dvd_mul_of_dvd_right (dvd_mul_right p q) _
  have hQ:q∣carrier152 r:=by rw[←hBM];exact dvd_mul_of_dvd_right (dvd_mul_left q p) _
  have hRG:=twice_carrier184 hr (by omega) (carrier_base184 hr hR)
  have hPG:=twice_carrier184 hp (by omega) (carrier_disjoint184 (by omega) ho hp hrp hP)
  have hQG:=twice_carrier184 hq (by omega) (carrier_disjoint184 (by omega) ho hq (by omega) hQ)
  have hRL:r∣L184 r p q*G:=by unfold L184;exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right r (r-1)) _) _
  have hPR:p∣R184 r p q*F:=by
    unfold R184
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right p q) _) _) _
  have hQR:q∣R184 r p q*F:=by
    unfold R184
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left q p) _) _) _
  refine ⟨?_,?_,?_⟩
  · intro H
    have J:=Nat.dvd_sub hRL H
    rw[hEq,Nat.add_sub_cancel_left] at J
    exact hRG J
  · intro H
    have J:=Nat.dvd_sub H hPR
    rw[hEq,Nat.add_sub_cancel_left] at J
    exact hPG J
  · intro H
    have J:=Nat.dvd_sub H hQR
    rw[hEq,Nat.add_sub_cancel_left] at J
    exact hQG J

/-- Exact valuation at every prime of a positive difference. -/
theorem positive_difference_val184 {X Y Z l:ℕ}(hl:l.Prime)
    (hX:X≠0)(hY:Y≠0)(hZ:Z≠0)(hEq:X=Y+Z):
    let x:=X.factorization l
    let y:=Y.factorization l
    let z:=Z.factorization l
    min x y≤z ∧ min x z=min y z ∧ (x≠y→min x y=z):=by
  dsimp only
  let x:=X.factorization l
  let y:=Y.factorization l
  let z:=Z.factorization l
  have D:∀ d:ℕ,d≤z→(d≤x↔d≤y):=by
    intro d hd
    have hD:l^d∣Z:=(hl.pow_dvd_iff_le_factorization hZ).mpr hd
    have hM:X≡Y [MOD l^d]:=by
      rw[hEq]
      have E:=Nat.modEq_zero_iff_dvd.mpr hD
      simpa using E.add_left Y
    have E:=hM.dvd_iff (dvd_refl (l^d))
    rw[hl.pow_dvd_iff_le_factorization hX,hl.pow_dvd_iff_le_factorization hY] at E
    exact E
  have hMin:min x y≤z:=by
    let d:=min x y
    have hDX:l^d∣X:=(hl.pow_dvd_iff_le_factorization hX).mpr (min_le_left x y)
    have hDY:l^d∣Y:=(hl.pow_dvd_iff_le_factorization hY).mpr (min_le_right x y)
    have H:=Nat.dvd_sub hDX hDY
    rw[hEq,Nat.add_sub_cancel_left] at H
    exact (hl.pow_dvd_iff_le_factorization hZ).mp H
  have hTrunc:min x z=min y z:=by
    apply le_antisymm
    · exact le_min ((D _ (min_le_right _ _)).mp (min_le_left _ _)) (min_le_right _ _)
    · exact le_min ((D _ (min_le_right _ _)).mpr (min_le_left _ _)) (min_le_right _ _)
  refine ⟨hMin,hTrunc,?_⟩
  intro hNe
  by_contra! hContra
  have hLt:min x y<z:=by omega
  by_cases hxy:x≤y
  · rw[min_eq_left hxy] at hLt hContra
    have H: min x z=x:=min_eq_left hLt.le
    rw[H] at hTrunc
    omega
  · have hyx:y≤x:=by omega
    rw[min_eq_right hyx] at hLt hContra
    have H:min y z=y:=min_eq_left hLt.le
    rw[H] at hTrunc
    omega

theorem factorization_product184 (S:Finset ℕ)(f:ℕ→ℕ)(l:ℕ)
    (h:∀ t∈S,f t≠0):
    (∏ t∈S,f t).factorization l=∑ t∈S,(f t).factorization l:=by
  classical
  induction S using Finset.induction_on with
  |empty=>simp
  |@insert t S ht ih=>
    have hS:∀ v∈S,f v≠0:=fun v hv=>h v (Finset.mem_insert_of_mem hv)
    have hP:(∏ v∈S,f v)≠0:=Finset.prod_ne_zero_iff.mpr hS
    rw[Finset.prod_insert ht,Nat.factorization_mul (h t (Finset.mem_insert_self _ _)) hP,
      Finsupp.add_apply,ih hS,Finset.sum_insert ht]


theorem power_subset184 (S U:Finset ℕ)(f:ℕ→ℕ)(b:ℕ)(hU:U⊆S)
    (h:∀ t∈U,b∣f t):b^U.card∣∏ t∈S,f t:=by
  have E:b^U.card∣∏ t∈U,f t:=by
    have H:=Finset.prod_dvd_prod_of_dvd (fun _=>b) f (fun t ht=>h t ht)
    simpa only[Finset.prod_const] using H
  exact dvd_trans E (Finset.prod_dvd_prod_of_subset _ _ _ hU)

/-- Mixed predecessor and successor supports need not be disjoint;
every common depth is paid for by the fixed positive cross carrier. -/
theorem mixed_sign184 (S U V:Finset ℕ)(b L R C:ℕ)(hU:U⊆S)(hV:V⊆S)
    (hMinus:∀ t∈U,b∣t-1)(hPlus:∀ t∈V,b∣t+1)
    (hEq:L*pPlus174 S=R*pMinus174 S+C):
    b^(min U.card V.card)∣C:=by
  let k:=min U.card V.card
  have hM:b^U.card∣pMinus174 S:=power_subset184 S U (fun t=>t-1) b hU hMinus
  have hP:b^V.card∣pPlus174 S:=power_subset184 S V (fun t=>t+1) b hV hPlus
  have hD1:b^k∣R*pMinus174 S:=
    dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow b (min_le_left _ _)) hM) _
  have hD2:b^k∣L*pPlus174 S:=
    dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow b (min_le_right _ _)) hP) _
  have I:=Nat.dvd_sub hD2 hD1
  rwa[hEq,Nat.add_sub_cancel_left] at I

theorem dyadic_ordered_root184 (x y k:ℕ)(hx:Odd x)(hy:Odd y)(hxy:x≤y)
    (hX:2^k∣primCarrier178 x)(hY:2^k∣primCarrier178 y):x≡y [MOD 2^k]:=by
  let Q:=y^3+y^2*x+y*x^2+x^3+4*(y+x)+7
  have hEq:primCarrier178 y=primCarrier178 x+(y-x)*Q:=by
    dsimp[Q,primCarrier178]
    zify[hxy]
    ring
  have hD:=Nat.dvd_sub hY hX
  rw[hEq,Nat.add_sub_cancel_left] at hD
  have hQ:Odd Q:=by
    apply Nat.odd_iff.mpr
    dsimp[Q]
    have X:=Nat.odd_iff.mp hx
    have Y:=Nat.odd_iff.mp hy
    simp[Nat.add_mod,Nat.mul_mod,Nat.pow_mod,X,Y]
  have hCop:(2^k).Coprime Q:=hQ.coprime_two_left.pow_left _
  exact (Nat.modEq_iff_dvd' hxy).mpr (hCop.dvd_of_dvd_mul_right hD)

theorem dyadic_root184 (x y k:ℕ)(hx:Odd x)(hy:Odd y)
    (hX:2^k∣primCarrier178 x)(hY:2^k∣primCarrier178 y):x≡y [MOD 2^k]:=by
  by_cases hxy:x≤y
  · exact dyadic_ordered_root184 x y k hx hy hxy hX hY
  · exact (dyadic_ordered_root184 y x k hy hx (by omega) hY hX).symm

theorem mixed_dyadic184 (r p q:ℕ)(S:Finset ℕ)(hr:Odd r)(hp:Odd p)
    (h:∀ t∈S,Odd t)
    (hEq:L184 r p q*pPlus174 S=R184 r p q*pMinus174 S+2*primCarrier178 r):
    2^S.card∣primCarrier178 r:=by
  have hM:2^S.card∣pMinus174 S:=power_subset184 S S (fun t=>t-1) 2 (Finset.Subset.refl _)
    (fun t ht=>by have E:=Nat.odd_iff.mp (h t ht);omega)
  have hP:2^S.card∣pPlus174 S:=power_subset184 S S (fun t=>t+1) 2 (Finset.Subset.refl _)
    (fun t ht=>by have E:=Nat.odd_iff.mp (h t ht);omega)
  have hL:2∣L184 r p q:=by
    unfold L184
    have E:=Nat.odd_iff.mp hr
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega:2∣r-1) _) _
  have hR:2∣R184 r p q:=by
    unfold R184
    have E:=Nat.odd_iff.mp hp
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by omega:2∣p-1) _) _
  have hD1:2*2^S.card∣R184 r p q*pMinus174 S:=Nat.mul_dvd_mul hR hM
  have hD2:2*2^S.card∣L184 r p q*pPlus174 S:=Nat.mul_dvd_mul hL hP
  have I:=Nat.dvd_sub hD2 hD1
  rw[hEq,Nat.add_sub_cancel_left] at I
  exact (Nat.mul_dvd_mul_iff_left (by decide:0 < 2)).mp I


/-- Exact, normalized mixed-sign constraints on all prime valuations.
The dyadic cap is strengthened to a unique odd residue at each depth. -/
private def MixedRules184 (r p q m:ℕ):Prop :=
  let S:=m.primeFactors
  let L:=L184 r p q
  let R:=R184 r p q
  let F:=pMinus174 S
  let G:=pPlus174 S
  let C:=2*primCarrier178 r
  L*G=R*F+C ∧
  r.Coprime ((p-1)*(q-1)*F) ∧
  (p*q).Coprime (((p^2+p+1)*(q^2+q+1))*G) ∧
  (∀ t∈S, (¬r∣t-1) ∧ (¬p∣t+1) ∧ (¬q∣t+1)) ∧
  (L*G).gcd (R*F)∣C ∧
  (∀ (U V:Finset ℕ),U⊆S→V⊆S→∀ b:ℕ,2≤b→
    (∀ t∈U,b∣t-1)→(∀ t∈V,b∣t+1)→
    b^(min U.card V.card)∣C ∧
    (b.Coprime 2→b^(min U.card V.card)∣primCarrier178 r)) ∧
  (∀ l:ℕ,l.Prime→
    let x:=L.factorization l+∑ t∈S,(t+1).factorization l
    let y:=R.factorization l+∑ t∈S,(t-1).factorization l
    let z:=C.factorization l
    min x y≤z ∧ min x z=min y z ∧ (x≠y→min x y=z)) ∧
  2^S.card∣primCarrier178 r ∧ r%16=3 ∧
  (∀ v:ℕ,Odd v → 2^S.card ∣ primCarrier178 v → (r ≡ v [MOD 2^S.card]))

theorem mixed_rules184 {u r s p q m B:ℕ}(hr:r.Prime)(hs:s.Prime)(hrs:r≠s)
    (hp:p.Prime)(hq:q.Prime)(hrp:r < p)(hpq:p < q)(hR:4096 ≤ r)
    (hu:Odd u)(hm:1 < m)(he:∀ t∈m.primeFactors,m.factorization t=1)
    (hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m)(hab:u+6=r^2*s)
    (hPhi:(u+6).totient=u.totient+12)(hSig:σ 1 (u+6)=σ 1 u+4)
    (hBM:B*(p*q)=carrier152 r)(hCard:4 ≤ m.primeFactors.card):
    MixedRules184 r p q m:=by
  try dsimp only
  let S:=m.primeFactors
  let L:=L184 r p q
  let R:=R184 r p q
  let F:=pMinus174 S
  let G:=pPlus174 S
  let C:=2*primCarrier178 r
  let P:=(p-1)*(q-1)
  let Q:=(p^2+p+1)*(q^2+q+1)
  have hm0:m≠0:=by omega
  have hrO:Odd r:=hr.odd_of_ne_two (by omega)
  have hpO:Odd p:=hp.odd_of_ne_two (by omega)
  have hOddM:Odd m:=hu.of_dvd_nat (by rw[hU];exact dvd_mul_left m _)
  have hOddT:∀ t∈S,Odd t:=fun t ht=>hOddM.of_dvd_nat (Nat.dvd_of_mem_primeFactors ht)
  have hT:∀ t∈S,2≤t:=fun t ht=>(Nat.prime_of_mem_primeFactors ht).two_le
  obtain ⟨hP,hSS⟩:=moments154 hr hs hrs hp hq hpq.ne hcp hcq hU hab hPhi hSig hBM
  obtain ⟨hMP,hMS⟩:=squarefree_moments154 hm0 he
  have hF:F=m.totient:=hMP.symm
  have hG:G=σ 1 m:=hMS.symm
  have hEq:L*G=R*F+C:=by rw[hF,hG];exact cross_identity184 r p q B m m.totient (σ 1 m) hr.one_le hBM hP hSS
  obtain ⟨hFR,hFP,hFQ⟩:=cross_forbidden184 hr hp hq (by omega) hrO hrp hpq hBM hEq
  have hRNo:¬r∣P*F:=by
    intro H
    apply hFR
    rw[show R*F=(r^2+r+1)*(p*q)*(P*F) by dsimp[R,R184,P];ring]
    exact dvd_mul_of_dvd_right H _
  have hPNo:¬p∣Q*G:=by
    intro H
    apply hFP
    rw[show L*G=r*(r-1)*(Q*G) by dsimp[L,L184,Q];ring]
    exact dvd_mul_of_dvd_right H _
  have hQNo:¬q∣Q*G:=by
    intro H
    apply hFQ
    rw[show L*G=r*(r-1)*(Q*G) by dsimp[L,L184,Q];ring]
    exact dvd_mul_of_dvd_right H _
  have hRP:r.Coprime (P*F):=hr.coprime_iff_not_dvd.mpr hRNo
  have hPQ:(p*q).Coprime (Q*G):=
    Nat.Coprime.mul_left (hp.coprime_iff_not_dvd.mpr hPNo) (hq.coprime_iff_not_dvd.mpr hQNo)
  have hLocal:∀ t∈S,(¬r∣t-1) ∧ (¬p∣t+1) ∧ (¬q∣t+1):=by
    intro t ht
    have H:t-1∣F:=Finset.dvd_prod_of_mem (fun v=>v-1) ht
    have J:t+1∣G:=Finset.dvd_prod_of_mem (fun v=>v+1) ht
    exact ⟨fun a=>hRNo (dvd_mul_of_dvd_right (dvd_trans a H) P),
      fun a=>hPNo (dvd_mul_of_dvd_right (dvd_trans a J) Q),
      fun a=>hQNo (dvd_mul_of_dvd_right (dvd_trans a J) Q)⟩
  have hGcd:(L*G).gcd (R*F)∣C:=by
    have E:=Nat.dvd_sub (Nat.gcd_dvd_left (L*G) (R*F)) (Nat.gcd_dvd_right (L*G) (R*F))
    have hSub:L*G-R*F=C:=by rw[hEq,Nat.add_sub_cancel_left]
    rwa[hSub] at E
  have hL:L≠0:=by
    have hRp:0 < r:=hr.pos
    have hZ:0 < r-1:=by omega
    dsimp[L,L184];positivity
  have hRR:R≠0:=by
    have hP:0 < p-1:=by omega
    have hQ:0 < q-1:=by omega
    have hpp:0 < p:=hp.pos
    have hqq:0 < q:=hq.pos
    dsimp[R,R184];positivity
  have hF0:F≠0:=Finset.prod_ne_zero_iff.mpr (fun t ht=>by have E:=hT t ht;omega)
  have hG0:G≠0:=Finset.prod_ne_zero_iff.mpr (fun t ht=>by omega)
  have hC0:C≠0:=by dsimp[C,primCarrier178];positivity
  have hD:2^S.card∣primCarrier178 r:=mixed_dyadic184 r p q S hrO hpO hOddT hEq
  have hD4:2^4∣primCarrier178 r:=dvd_trans (pow_dvd_pow 2 hCard) hD
  have hR16:r%16=3:=by
    have E:=dyadic_root184 r 3 4 hrO (by decide) hD4 (by decide)
    exact E
  refine ⟨hEq,hRP,hPQ,hLocal,hGcd,?_,?_,hD,hR16,?_⟩
  · intro U V hS1 hS2 b _ hM hP
    have H:=mixed_sign184 S U V b L R C hS1 hS2 hM hP hEq
    exact ⟨H,fun hc=>(hc.pow_left _).dvd_of_dvd_mul_left H⟩
  · intro l hl
    have H:=positive_difference_val184 hl (mul_ne_zero hL hG0) (mul_ne_zero hRR hF0) hC0 hEq
    dsimp only at H ⊢
    rw[Nat.factorization_mul hL hG0,Nat.factorization_mul hRR hF0,Finsupp.add_apply,Finsupp.add_apply] at H
    have E1:=factorization_product184 S (fun t=>t+1) l (fun t ht=>by omega)
    have E2:=factorization_product184 S (fun t=>t-1) l (fun t ht=>by have E:=hT t ht;omega)
    change G.factorization l=∑ t∈S,(t+1).factorization l at E1
    change F.factorization l=∑ t∈S,(t-1).factorization l at E2
    rw[E1,E2] at H
    exact H
  · intro v hv hV
    exact dyadic_root184 r v S.card hrO hv hD hV


private def v2185 (n:ℕ):ℕ:=n.factorization 2

theorem v2_odd185 {n:ℕ}(hn:Odd n):v2185 n=0:=by
  unfold v2185
  apply Nat.factorization_eq_zero_of_not_dvd
  intro H
  have E:=Nat.mod_eq_zero_of_dvd H
  have J:=Nat.odd_iff.mp hn
  omega

theorem v2_mul185 (a b:ℕ)(ha:a ≠ 0)(hb:b ≠ 0):v2185 (a*b)=v2185 a+v2185 b:=by
  simp only[v2185,Nat.factorization_mul ha hb,Finsupp.add_apply]

theorem odd_mod4_185 {n:ℕ}(hn:Odd n):n%4=1∨n%4=3:=by
  have H:=Nat.odd_iff.mp hn
  omega

theorem v2_even185 {n:ℕ}(hn:0 < n)(hEven:Even n):
    1 ≤ v2185 n ∧ (v2185 n=1↔n%4=2) ∧ (2 ≤ v2185 n↔n%4=0):=by
  have hD:2∣n:=even_iff_two_dvd.mp hEven
  have hOne:1 ≤ v2185 n:=by
    unfold v2185
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega:n ≠ 0)).mp
    simpa using hD
  have hTwo:2 ≤ v2185 n↔n%4=0:=by
    unfold v2185
    rw[←Nat.prime_two.pow_dvd_iff_le_factorization (by omega:n ≠ 0)]
    simpa using (Nat.dvd_iff_mod_eq_zero (m:=4) (n:=n))
  have hMod:=Nat.mod_eq_zero_of_dvd hD
  exact ⟨hOne,by omega,hTwo⟩

theorem adjacent185 {t:ℕ}(ht:2 ≤ t)(ho:Odd t):
    1 ≤ v2185 (t-1) ∧ 1 ≤ v2185 (t+1) ∧
      (v2185 (t-1)=1↔t%4=3) ∧ (v2185 (t+1)=1↔t%4=1) ∧
      (2 ≤ v2185 (t-1)↔t%4=1) ∧ (2 ≤ v2185 (t+1)↔t%4=3):=by
  have hM:Even (t-1):=by rw[Nat.even_iff];have H:=Nat.odd_iff.mp ho;omega
  have hP:Even (t+1):=by rw[Nat.even_iff];have H:=Nat.odd_iff.mp ho;omega
  obtain ⟨hM1,hM2,hM3⟩:=v2_even185 (by omega:0 < t-1) hM
  obtain ⟨hP1,hP2,hP3⟩:=v2_even185 (by omega:0 < t+1) hP
  have hMod:=odd_mod4_185 ho
  exact ⟨hM1,hP1,by omega,by omega,by omega,by omega⟩

private def count1185 (S:Finset ℕ):ℕ:=(S.filter fun t=>t%4=1).card
private def count3185 (S:Finset ℕ):ℕ:=(S.filter fun t=>t%4=3).card
private def minusEx185 (S:Finset ℕ):ℕ:=∑ t∈S,(v2185 (t-1)-1)
private def plusEx185 (S:Finset ℕ):ℕ:=∑ t∈S,(v2185 (t+1)-1)

theorem support_arith185 (S:Finset ℕ)(h:∀ t∈S,2 ≤ t∧Odd t):
    count1185 S+count3185 S=S.card ∧
    count1185 S≤ minusEx185 S ∧ count3185 S≤ plusEx185 S ∧
    (minusEx185 S=0↔count1185 S=0) ∧ (plusEx185 S=0↔count3185 S=0) ∧
    (∑ t∈S,v2185 (t-1))=S.card+minusEx185 S ∧
    (∑ t∈S,v2185 (t+1))=S.card+plusEx185 S:=by
  classical
  induction S using Finset.induction_on with
  |empty=>simp[count1185,count3185,minusEx185,plusEx185]
  |@insert t S ht ih=>
    have hS:∀ v∈S,2 ≤ v∧Odd v:=fun v hv=>h v (Finset.mem_insert_of_mem hv)
    obtain ⟨hCount,hM,hP,hM0,hP0,hMS,hPS⟩:=ih hS
    obtain ⟨ht2,htOdd⟩:=h t (Finset.mem_insert_self _ _)
    obtain ⟨h1,h2,h3,h4,h5,h6⟩:=adjacent185 ht2 htOdd
    have hMod:=odd_mod4_185 htOdd
    have hME:minusEx185 (insert t S)=v2185 (t-1)-1+minusEx185 S:=by simp[minusEx185,ht]
    have hPE:plusEx185 (insert t S)=v2185 (t+1)-1+plusEx185 S:=by simp[plusEx185,ht]
    rw[hME,hPE,Finset.card_insert_of_notMem ht,Finset.sum_insert ht,Finset.sum_insert ht]
    rcases hMod with hMod|hMod
    · have hN:t%4 ≠ 3:=by omega
      have E1:count1185 (insert t S)=count1185 S+1:=by simp[count1185,Finset.filter_insert,hMod,ht]
      have E3:count3185 (insert t S)=count3185 S:=by simp[count3185,Finset.filter_insert,hN]
      rw[E1,E3]
      have hA:=h5.mpr hMod
      have hB:=h4.mpr hMod
      omega
    · have hN:t%4 ≠ 1:=by omega
      have E1:count1185 (insert t S)=count1185 S:=by simp[count1185,Finset.filter_insert,hN]
      have E3:count3185 (insert t S)=count3185 S+1:=by simp[count3185,Finset.filter_insert,hMod,ht]
      rw[E1,E3]
      have hA:=h3.mpr hMod
      have hB:=h6.mpr hMod
      omega


theorem product_mod4_185 (S:Finset ℕ)(h:∀ t∈S,Odd t):
    pProd174 S%4=if Even (count3185 S) then 1 else 3:=by
  classical
  induction S using Finset.induction_on with
  |empty=>simp[pProd174,count3185]
  |@insert t S ht ih=>
    have hS:∀ v∈S,Odd v:=fun v hv=>h v (Finset.mem_insert_of_mem hv)
    have hMod:=odd_mod4_185 (h t (Finset.mem_insert_self _ _))
    have IH:=ih hS
    have E:pProd174 (insert t S)%4=(t%4*(pProd174 S%4))%4:=by
      unfold pProd174
      rw[Finset.prod_insert ht,Nat.mul_mod]
    rw[E,IH]
    rcases hMod with hMod|hMod
    · have hN:t%4 ≠ 3:=by omega
      have E3:count3185 (insert t S)=count3185 S:=by simp[count3185,Finset.filter_insert,hN]
      rw[E3,hMod]
      split <;> decide
    · have E3:count3185 (insert t S)=count3185 S+1:=by simp[count3185,Finset.filter_insert,hMod,ht]
      rw[E3,hMod]
      by_cases hE:Even (count3185 S)
      · have hN:¬Even (count3185 S+1):=by rw[Nat.even_iff];have H:=Nat.even_iff.mp hE;omega
        rw[if_pos hE,if_neg hN] <;> decide
      · have hN:Even (count3185 S+1):=by rw[Nat.even_iff];have H:¬count3185 S%2=0:=fun J=>hE (Nat.even_iff.mpr J);omega
        rw[if_neg hE,if_pos hN] <;> decide

/-- Abstract exact three-depth classification.  The excess over k
forces either the plus-heavy or minus-heavy sign distribution. -/
theorem depth_cases185 (k a c A C vp vq g:ℕ)
    (hk:4 ≤ k)(ha:Even a)(hc:Even c)(hCount:a+c=k)
    (hA:a≤ A)(hC:c≤ C)(hAz:A=0↔a=0)(hCz:C=0↔c=0)
    (hp:1 ≤ vp)(hq:1 ≤ vq)
    (hMin:min (1+k+C) (k+vp+vq+A)≤ 1+g)
    (hExact:1+k+C ≠ k+vp+vq+A→min (1+k+C) (k+vp+vq+A)=1+g):
    k≤ g ∧
    (g=k↔c=0) ∧
    (g=k+1↔a=0∧vp=1∧vq=1) ∧
    (g=k+2↔(c=2∧C=2)∨(a=0∧vp+vq=3)) ∧
    (∀ d:ℕ,g=k+d→c≤ d∨a+1 ≤ d):=by
  have ha2:=Nat.even_iff.mp ha
  have hc2:=Nat.even_iff.mp hc
  by_cases hxy:1+k+C≤ k+vp+vq+A
  · rw[min_eq_left hxy] at hMin hExact
    by_cases hEq:1+k+C=k+vp+vq+A
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      intro d hd
      omega
    · have H:=hExact hEq
      refine ⟨by omega,by omega,by omega,by omega,?_⟩
      intro d hd
      omega
  · have hyx:k+vp+vq+A≤ 1+k+C:=by omega
    rw[min_eq_right hyx] at hMin hExact
    have H:=hExact (by omega)
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    intro d hd
    omega


private theorem odd_quadratic185 (t:ℕ)(ht:Odd t):Odd (t^2+t+1):=by
  apply Nat.odd_iff.mpr
  have H:=Nat.odd_iff.mp ht
  simp[Nat.add_mod,Nat.mul_mod,Nat.pow_mod,H]

theorem coefficient_val185 (r p q:ℕ)(hr:1 < r)(hp:1 < p)(hq:1 < q)
    (hr4:r%4=3)(hrO:Odd r)(hpO:Odd p)(hqO:Odd q):
    v2185 (L184 r p q)=1 ∧ v2185 (R184 r p q)=v2185 (p-1)+v2185 (q-1):=by
  let G:=(p^2+p+1)*(q^2+q+1)
  let W:=(r^2+r+1)*(p*q)
  have hGO:Odd G:=(odd_quadratic185 p hpO).mul (odd_quadratic185 q hqO)
  have hWO:Odd W:=(odd_quadratic185 r hrO).mul (hpO.mul hqO)
  have hL:L184 r p q=(r-1)*(r*G):=by dsimp[L184,G];ring
  have hR:R184 r p q=W*((p-1)*(q-1)):=by dsimp[R184,W]
  have hL0:0 < r*G:=by dsimp[G];positivity
  have hW0:0 < W:=by dsimp[W];positivity
  have hP0:0 < (p-1)*(q-1):=Nat.mul_pos (by omega) (by omega)
  constructor
  · rw[hL,v2_mul185 _ _ (by omega) hL0.ne',v2_odd185 (hrO.mul hGO),add_zero]
    exact ((adjacent185 (by omega:2 ≤ r) hrO).2.2.1).mpr hr4
  · rw[hR,v2_mul185 _ _ hW0.ne' hP0.ne',v2_odd185 hWO,zero_add,v2_mul185 _ _ (by omega) (by omega)]

private theorem odd_square_mod4_185 (t:ℕ)(ho:Odd t):t^2≡1 [MOD 4]:=by
  rcases odd_mod4_185 ho with h|h
  · change t^2%4=1;rw[Nat.pow_mod,h] <;> decide
  · change t^2%4=1;rw[Nat.pow_mod,h] <;> decide

theorem cofactor_mod4_185 {u r s p q m:ℕ}(hr:Odd r)(hp:Odd p)(hq:Odd q)
    (hs:s%8=3)(hU:u=p^2*q^2*m)(hab:u+6=r^2*s):m%4=1:=by
  have h1:=odd_square_mod4_185 r hr
  have h2:=odd_square_mod4_185 p hp
  have h3:=odd_square_mod4_185 q hq
  have hS:s≡3 [MOD 4]:=by change s%4=3;omega
  have hAB:(u+6)≡3 [MOD 4]:=by
    rw[hab]
    simpa using h1.mul hS
  have hU1:u≡1 [MOD 4]:=by change u%4=1;change (u+6)%4=3 at hAB;omega
  have H:u≡m [MOD 4]:=by
    rw[hU]
    simpa using (h2.mul h3).mul_right m
  exact H.symm.trans hU1

private def DepthRules185 (r p q m:ℕ):Prop :=
  let S:=m.primeFactors
  let k:=S.card
  let a:=count1185 S
  let c:=count3185 S
  let A:=minusEx185 S
  let C:=plusEx185 S
  let vp:=v2185 (p-1)
  let vq:=v2185 (q-1)
  let g:=v2185 (primCarrier178 r)
  m%4=1 ∧ Even a ∧ Even c ∧ a+c=k ∧
  a≤ A ∧ c≤ C ∧ (A=0↔a=0) ∧ (C=0↔c=0) ∧
  v2185 (pMinus174 S)=k+A ∧ v2185 (pPlus174 S)=k+C ∧
  v2185 (L184 r p q)=1 ∧ v2185 (R184 r p q)=vp+vq ∧
  k≤ g ∧
  (g=k↔c=0) ∧
  (g=k+1↔a=0∧vp=1∧vq=1) ∧
  (g=k+2↔(c=2∧C=2)∨(a=0∧vp+vq=3)) ∧
  (∀ d:ℕ,g=k+d→c≤ d∨a+1 ≤ d)

theorem depth_rules185 {u r s p q m B:ℕ}(hr:r.Prime)(hs:s.Prime)(hrs:r ≠ s)
    (hp:p.Prime)(hq:q.Prime)(hrp:r < p)(hpq:p < q)(hR:4096 ≤ r)
    (hr4:r%4=3)(hs8:s%8=3)(hu:Odd u)(hm:1 < m)
    (he:∀ t∈m.primeFactors,m.factorization t=1)
    (hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m)(hab:u+6=r^2*s)
    (hPhi:(u+6).totient=u.totient+12)(hSig:σ 1 (u+6)=σ 1 u+4)
    (hBM:B*(p*q)=carrier152 r)(hCard:4 ≤ m.primeFactors.card)(hEven:Even m.primeFactors.card):
    DepthRules185 r p q m:=by
  let S:=m.primeFactors
  let L:=L184 r p q
  let R:=R184 r p q
  let F:=pMinus174 S
  let G:=pPlus174 S
  let H:=primCarrier178 r
  let k:=S.card
  let a:=count1185 S
  let c:=count3185 S
  let A:=minusEx185 S
  let C:=plusEx185 S
  let vp:=v2185 (p-1)
  let vq:=v2185 (q-1)
  let g:=v2185 H
  have hm0:m ≠ 0:=by omega
  have hrO:Odd r:=hr.odd_of_ne_two (by omega)
  have hpO:Odd p:=hp.odd_of_ne_two (by omega)
  have hqO:Odd q:=hq.odd_of_ne_two (by omega)
  have hOddM:Odd m:=hu.of_dvd_nat (by rw[hU];exact dvd_mul_left m _)
  have hOddT:∀ t∈S,Odd t:=fun t ht=>hOddM.of_dvd_nat (Nat.dvd_of_mem_primeFactors ht)
  have hT:∀ t∈S,2 ≤ t:=fun t ht=>(Nat.prime_of_mem_primeFactors ht).two_le
  obtain ⟨hP,hSS⟩:=moments154 hr hs hrs hp hq hpq.ne hcp hcq hU hab hPhi hSig hBM
  obtain ⟨hMP,hMS⟩:=squarefree_moments154 hm0 he
  have hF:F=m.totient:=hMP.symm
  have hG:G=σ 1 m:=hMS.symm
  have hEq:L*G=R*F+2*H:=by rw[hF,hG];exact cross_identity184 r p q B m m.totient (σ 1 m) hr.one_le hBM hP hSS
  have hM4:=cofactor_mod4_185 hrO hpO hqO hs8 hU hab
  obtain ⟨hCount,hA,hC,hAz,hCz,hSumA,hSumC⟩:=support_arith185 S (fun t ht=>⟨hT t ht,hOddT t ht⟩)
  have hProduct:pProd174 S=m:=product156 hm0 he
  have hParity:=product_mod4_185 S hOddT
  rw[hProduct,hM4] at hParity
  have hc:Even c:=by
    by_contra hn
    rw[if_neg hn] at hParity
    omega
  have ha:Even a:=by
    have H:=Nat.even_iff.mp hEven
    have I:=Nat.even_iff.mp hc
    change a+c=k at hCount
    change k%2=0 at H
    exact Nat.even_iff.mpr (by omega)
  have hVf:v2185 F=k+A:=by
    have J:=factorization_product184 S (fun t=>t-1) 2 (fun t ht=>by have E:=hT t ht;omega)
    change v2185 F=∑ t∈S,v2185 (t-1) at J
    exact J.trans hSumA
  have hVg:v2185 G=k+C:=by
    have J:=factorization_product184 S (fun t=>t+1) 2 (fun t _=>by omega)
    change v2185 G=∑ t∈S,v2185 (t+1) at J
    exact J.trans hSumC
  obtain ⟨hVL,hVR⟩:=coefficient_val185 r p q (by omega) (by omega) (by omega) hr4 hrO hpO hqO
  have hL:L ≠ 0:=by
    have hrP:0 < r:=hr.pos
    have hrM:0 < r-1:=by omega
    dsimp[L,L184]
    positivity
  have hRR:R ≠ 0:=by
    have hpp:0 < p:=hp.pos
    have hqq:0 < q:=hq.pos
    have hP:0 < p-1:=by omega
    have hQ:0 < q-1:=by omega
    dsimp[R,R184];positivity
  have hF0:F ≠ 0:=Finset.prod_ne_zero_iff.mpr (fun t ht=>by have E:=hT t ht;omega)
  have hG0:G ≠ 0:=Finset.prod_ne_zero_iff.mpr (fun t _=>by omega)
  have hH0:H ≠ 0:=by dsimp[H,primCarrier178];positivity
  have hZ:(2*H)≠0:=mul_ne_zero (by decide) hH0
  have Hval:=positive_difference_val184 Nat.prime_two (mul_ne_zero hL hG0) (mul_ne_zero hRR hF0) hZ hEq
  dsimp only at Hval
  change min (v2185 (L*G)) (v2185 (R*F))≤ v2185 (2*H) ∧
    min (v2185 (L*G)) (v2185 (2*H))=min (v2185 (R*F)) (v2185 (2*H)) ∧
    (v2185 (L*G)≠v2185 (R*F)→min (v2185 (L*G)) (v2185 (R*F))=v2185 (2*H)) at Hval
  have hX:v2185 (L*G)=1+k+C:=by rw[v2_mul185 _ _ hL hG0,hVL,hVg];omega
  have hY:v2185 (R*F)=k+vp+vq+A:=by rw[v2_mul185 _ _ hRR hF0,hVR,hVf];dsimp[vp,vq];omega
  have hZval:v2185 (2*H)=1+g:=by rw[v2_mul185 _ _ (by decide) hH0,show v2185 2=1 from Nat.prime_two.factorization_self]
  rw[hX,hY,hZval] at Hval
  have hpv:1 ≤ vp:=(adjacent185 (by omega:2 ≤ p) hpO).1
  have hqv:1 ≤ vq:=(adjacent185 (by omega:2 ≤ q) hqO).1
  have hK:4 ≤ k:=hCard
  have D:=depth_cases185 k a c A C vp vq g hK ha hc hCount hA hC hAz hCz hpv hqv Hval.1 Hval.2.2
  exact ⟨hM4,ha,hc,hCount,hA,hC,hAz,hCz,hVf,hVg,hVL,hVR,D⟩

private def count8187 (S:Finset ℕ)(a:ℕ):ℕ:=(S.filter fun t=>t%8=a).card

private theorem residue8_187 {t:ℕ}(ht:Odd t):t%8=1∨t%8=3∨t%8=5∨t%8=7:=by
  have H:=Nat.odd_iff.mp ht
  omega

private theorem high_minus187 {t:ℕ}(ht:2 ≤ t)(h:t%8=1):3 ≤ v2185 (t-1):=by
  unfold v2185
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega:t-1≠0)).mp
  change 8∣t-1
  apply Nat.dvd_iff_mod_eq_zero.mpr
  omega

private theorem high_plus187 {t:ℕ}(h:t%8=7):3 ≤ v2185 (t+1):=by
  unfold v2185
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega:t+1≠0)).mp
  change 8∣t+1
  apply Nat.dvd_iff_mod_eq_zero.mpr
  omega

/-- The extra depths on the predecessor and successor sides retain the
full residue-eight populations, not just the two classes modulo four. -/
theorem support8_187 (S:Finset ℕ)(h:∀ t∈S,2 ≤ t∧Odd t):
    count1185 S=count8187 S 1+count8187 S 5 ∧
    count3185 S=count8187 S 3+count8187 S 7 ∧
    count1185 S+count8187 S 1≤ minusEx185 S ∧
    count3185 S+count8187 S 7≤ plusEx185 S:=by
  classical
  induction S using Finset.induction_on with
  |empty=>simp[count1185,count3185,count8187,minusEx185,plusEx185]
  |@insert t S ht ih=>
    have hS:∀ v∈S,2 ≤ v∧Odd v:=fun v hv=>h v (Finset.mem_insert_of_mem hv)
    obtain ⟨h1,h3,hM,hP⟩:=ih hS
    obtain ⟨ht2,htOdd⟩:=h t (Finset.mem_insert_self _ _)
    obtain ⟨hV1,hV2,hV3,hV4,hV5,hV6⟩:=adjacent185 ht2 htOdd
    have hME:minusEx185 (insert t S)=v2185 (t-1)-1+minusEx185 S:=by simp[minusEx185,ht]
    have hPE:plusEx185 (insert t S)=v2185 (t+1)-1+plusEx185 S:=by simp[plusEx185,ht]
    have step8 (a:ℕ):count8187 (insert t S) a=count8187 S a+(if t%8=a then 1 else 0):=by
      by_cases H:t%8=a <;> simp[count8187,Finset.filter_insert,H,ht]
    have step1:count1185 (insert t S)=count1185 S+(if t%4=1 then 1 else 0):=by
      by_cases H:t%4=1 <;> simp[count1185,Finset.filter_insert,H,ht]
    have step3:count3185 (insert t S)=count3185 S+(if t%4=3 then 1 else 0):=by
      by_cases H:t%4=3 <;> simp[count3185,Finset.filter_insert,H,ht]
    rw[hME,hPE,step1,step3,step8 1,step8 3,step8 5,step8 7]
    rcases residue8_187 htOdd with H|H|H|H
    · have h4:t%4=1:=by omega
      have hHigh:=high_minus187 ht2 H
      simp[H,h4];omega
    · have h4:t%4=3:=by omega
      have hLow:=hV6.mpr h4
      simp[H,h4];omega
    · have h4:t%4=1:=by omega
      have hLow:=hV5.mpr h4
      simp[H,h4];omega
    · have h4:t%4=3:=by omega
      have hHigh:=high_plus187 H
      simp[H,h4];omega

/-- The multiplicative two-bit character of the complete odd support. -/
theorem product8_187 (S:Finset ℕ)(h:∀ t∈S,Odd t):
    pProd174 S≡3^(count8187 S 3+count8187 S 7)*5^(count8187 S 5+count8187 S 7) [MOD 8]:=by
  classical
  induction S using Finset.induction_on with
  |empty=>simp[pProd174,count8187,Nat.ModEq]
  |@insert t S ht ih=>
    have H:=ih (fun v hv=>h v (Finset.mem_insert_of_mem hv))
    have step8 (a:ℕ):count8187 (insert t S) a=count8187 S a+(if t%8=a then 1 else 0):=by
      by_cases J:t%8=a <;> simp[count8187,Finset.filter_insert,J,ht]
    have hE:pProd174 (insert t S)=t*pProd174 S:=by simp[pProd174,ht]
    rw[hE,step8 3,step8 5,step8 7]
    rcases residue8_187 (h t (Finset.mem_insert_self _ _)) with R|R|R|R
    · have T:t≡1 [MOD 8]:=by exact R
      simp[R] 
      simpa only[one_mul] using T.mul H
    · have T:t≡3 [MOD 8]:=by exact R
      simp[R]
      rw[show count8187 S 3+1+count8187 S 7=(count8187 S 3+count8187 S 7)+1 by omega,pow_succ]
      convert T.mul H using 1 <;> ring
    · have T:t≡5 [MOD 8]:=by exact R
      simp[R]
      rw[show count8187 S 5+1+count8187 S 7=(count8187 S 5+count8187 S 7)+1 by omega,pow_succ]
      convert T.mul H using 1 <;> ring
    · have T:t≡3*5 [MOD 8]:=by change t%8=7;exact R
      simp[R]
      rw[←add_assoc (count8187 S 5),←add_assoc (count8187 S 3),pow_succ,pow_succ]
      convert T.mul H using 1 <;> ring

private theorem power_3or5_187 (b k:ℕ)(hb:b=3∨b=5):
    b^k%8=if Even k then 1 else b:=by
  induction k with
  |zero=>simp
  |succ k ih=>
    rw[pow_succ,Nat.mul_mod,ih]
    by_cases H:Even k
    · have J:¬Even (k+1):=by rw[Nat.even_iff];have E:=Nat.even_iff.mp H;omega
      rw[if_pos H,if_neg J]
      rcases hb with R|R <;> rw[R] <;> decide
    · have J:Even (k+1):=by rw[Nat.even_iff];have E:k%2≠0:=fun F=>H (Nat.even_iff.mpr F);omega
      rw[if_neg H,if_pos J]
      rcases hb with R|R <;> rw[R] <;> decide

theorem product8_parity187 (S:Finset ℕ)(h:∀ t∈S,Odd t)(hP:pProd174 S%8=5):
    Even (count8187 S 3+count8187 S 7) ∧ Odd (count8187 S 5+count8187 S 7):=by
  have E:=product8_187 S h
  change pProd174 S%8=(3^(count8187 S 3+count8187 S 7)*5^(count8187 S 5+count8187 S 7))%8 at E
  rw[hP,Nat.mul_mod,power_3or5_187 3 _ (by decide),power_3or5_187 5 _ (by decide)] at E
  by_cases H:Even (count8187 S 3+count8187 S 7)
  · rw[if_pos H] at E
    by_cases J:Even (count8187 S 5+count8187 S 7)
    · rw[if_pos J] at E
      contradiction
    · exact ⟨H, Nat.not_even_iff_odd.mp J⟩
  · rw[if_neg H] at E
    split_ifs at E <;> contradiction

private theorem odd_square_mod8_187 (t:ℕ)(ho:Odd t):t^2≡1 [MOD 8]:=by
  rcases residue8_187 ho with h|h|h|h <;> change t^2%8=1 <;> rw[Nat.pow_mod,h] <;> decide

theorem cofactor_mod8_187 {u r s p q m:ℕ}(hr:Odd r)(hp:Odd p)(hq:Odd q)
    (hs:s%8=3)(hU:u=p^2*q^2*m)(hab:u+6=r^2*s):m%8=5:=by
  have h1:=odd_square_mod8_187 r hr
  have h2:=odd_square_mod8_187 p hp
  have h3:=odd_square_mod8_187 q hq
  have hS:s≡3 [MOD 8]:=hs
  have hAB:(u+6)≡3 [MOD 8]:=by rw[hab];simpa using h1.mul hS
  have hU1:u≡5 [MOD 8]:=by change u%8=5;change (u+6)%8=3 at hAB;omega
  have H:u≡m [MOD 8]:=by rw[hU];simpa using (h2.mul h3).mul_right m
  exact H.symm.trans hU1

private def oddPart187 (n:ℕ):ℕ:=n/2^v2185 n

private theorem split2_187 (n:ℕ):2^v2185 n*oddPart187 n=n:=by
  unfold v2185 oddPart187
  exact Nat.ordProj_mul_ordCompl_eq_self n 2

private theorem oddPart_odd187 {n:ℕ}(hn:n≠0):Odd (oddPart187 n):=by
  apply Nat.not_even_iff_odd.mp
  rw[even_iff_two_dvd]
  exact Nat.not_dvd_ordCompl Nat.prime_two hn

private theorem two_pow_shift187 (a b:ℕ)(h:a≤ b):2^b=2^a*2^(b-a):=by
  rw[←pow_add,Nat.add_sub_cancel' h]

/-- Divide a positive difference by the smallest dyadic power. The
equal-valuation case necessarily consumes an additional binary digit.
All three cases retain the exact odd-part equality, not just valuation. -/
theorem normalized_difference187 {X Y Z:ℕ}(hX:X≠0)(hY:Y≠0)(hZ:Z≠0)(hEq:X=Y+Z):
    let x:=v2185 X
    let y:=v2185 Y
    let z:=v2185 Z
    (x < y → z=x ∧ oddPart187 X=2^(y-x)*oddPart187 Y+oddPart187 Z) ∧
    (y < x → z=y ∧ 2^(x-y)*oddPart187 X=oddPart187 Y+oddPart187 Z) ∧
    (x=y → x < z ∧ oddPart187 X=oddPart187 Y+2^(z-x)*oddPart187 Z):=by
  dsimp only
  let x:=v2185 X
  let y:=v2185 Y
  let z:=v2185 Z
  let a:=oddPart187 X
  let b:=oddPart187 Y
  let c:=oddPart187 Z
  have hval:=positive_difference_val184 Nat.prime_two hX hY hZ hEq
  change min x y≤ z ∧ min x z=min y z ∧ (x≠y→min x y=z) at hval
  have hA:2^x*a=X:=split2_187 X
  have hB:2^y*b=Y:=split2_187 Y
  have hC:2^z*c=Z:=split2_187 Z
  have ha:Odd a:=oddPart_odd187 hX
  have hb:Odd b:=oddPart_odd187 hY
  have hc:Odd c:=oddPart_odd187 hZ
  change (x < y → z=x ∧ a=2^(y-x)*b+c) ∧
    (y < x → z=y ∧ 2^(x-y)*a=b+c) ∧ (x=y → x < z ∧ a=b+2^(z-x)*c)
  constructor
  · intro h
    have hz:z=x:=by have J:=hval.2.2 h.ne;rw[min_eq_left h.le] at J;omega
    refine ⟨hz,?_⟩
    rw[two_pow_shift187 x y h.le] at hB
    rw[hz] at hC
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^x by positivity)
    nlinarith only[hEq,hA,hB,hC]
  constructor
  · intro h
    have hz:z=y:=by have J:=hval.2.2 h.ne.symm;rw[min_eq_right h.le] at J;omega
    refine ⟨hz,?_⟩
    rw[two_pow_shift187 y x h.le] at hA
    rw[hz] at hC
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^y by positivity)
    nlinarith only[hEq,hA,hB,hC]
  · intro h
    have hz:x≤ z:=by have J:=hval.1;rw[←h,min_self] at J;exact J
    have H:a=b+2^(z-x)*c:=by
      rw[←h] at hB
      rw[two_pow_shift187 x z hz] at hC
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^x by positivity)
      nlinarith only[hEq,hA,hB,hC]
    have hz':x < z:=by
      by_contra! hNo
      have E:z=x:=by omega
      rw[E,Nat.sub_self,pow_zero,one_mul] at H
      have E1:=Nat.odd_iff.mp ha
      have E2:=Nat.odd_iff.mp hb
      have E3:=Nat.odd_iff.mp hc
      omega
    exact ⟨hz',H⟩

/-- The non-square primitive carrier has a fixed odd unit modulo eight
in the ordered-sector residue class r ≡ 3 mod 16. -/
theorem carrier_unit187 (r:ℕ)(hr:r%16=3):
    (r-1)*carrier152 r%32=20 ∧
    4∣(r-1)*carrier152 r ∧ ((r-1)*carrier152 r/4)%8=5:=by
  have hR':(r-1)%16=2:=by omega
  have hF:carrier152 r%16=10:=by
    unfold carrier152
    simp[Nat.add_mod,Nat.mul_mod,Nat.pow_mod,hr,hR']
  let a:=(r-1)/16
  let b:=carrier152 r/16
  have A:r-1=16*a+2:=by
    have H:=Nat.mod_add_div (r-1) 16
    rw[hR'] at H
    dsimp[a];omega
  have B:carrier152 r=16*b+10:=by
    have H:=Nat.mod_add_div (carrier152 r) 16
    rw[hF] at H
    dsimp[b];omega
  have E:(r-1)*carrier152 r=32*(8*a*b+5*a+b)+20:=by rw[A,B];ring
  have hMod:(r-1)*carrier152 r%32=20:=by rw[E,Nat.mul_add_mod_self_left] <;> decide
  have hD:4∣(r-1)*carrier152 r:=by
    rw[E]
    exact ⟨8*(8*a*b+5*a+b)+5,by ring⟩
  have hUnit:((r-1)*carrier152 r/4)%8=5:=by
    rw[E,show 32*(8*a*b+5*a+b)+20=4*(8*(8*a*b+5*a+b)+5) by ring]
    rw[Nat.mul_div_cancel_left _ (by decide:0 < 4),Nat.mul_add_mod_self_left] <;> decide
  exact ⟨hMod,hD,hUnit⟩

private theorem power4mod8_187 (d:ℕ):
    4^d%8=if d=0 then 1 else if d=1 then 4 else 0:=by
  cases d with
  |zero=>decide
  |succ d=>
    cases d with
    |zero=>decide
    |succ d=>
      have H:4^(d+1+1)=16*4^d:=by rw[pow_succ,pow_succ];ring
      change 4^(d+1+1)%8=_
      rw[H]
      simp[Nat.mul_mod]

/-- Normalize the primitive squared carrier pair by 4^k.
The first odd carrier is a square unit; the second is 5 times
a square unit. At every excess depth this gives an exact mod-eight
difference, including the equal-valuation cancellation case. -/
theorem primitive_dyadic187 (r p q k:ℕ)(hr:r%16=3)(hrO:Odd r)(hpO:Odd p)(hqO:Odd q)
    (hk:1 ≤ k)(hg:k ≤ v2185 (primCarrier178 r)):
    let H:=primCarrier178 r
    let g:=v2185 H
    let D:=((r-1)*carrier152 r)/4
    let X0:=4^(g-k)*((p*q)*oddPart187 H)^2
    let Y0:=(r*((p^2+p+1)*(q^2+q+1)))^2*D
    primX178 r p q=4^k*X0 ∧ primY178 r p q k=4^k*Y0 ∧
    X0%8=(if g=k then 1 else if g=k+1 then 4 else 0) ∧ Y0%8=5:=by
  dsimp only
  let H:=primCarrier178 r
  let g:=v2185 H
  let D:=((r-1)*carrier152 r)/4
  let U:=(p*q)*oddPart187 H
  let V:=r*((p^2+p+1)*(q^2+q+1))
  let X0:=4^(g-k)*U^2
  let Y0:=V^2*D
  change k ≤ g at hg
  have hH0:H≠0:=by dsimp[H,primCarrier178];positivity
  have hU:Odd U:=(hpO.mul hqO).mul (oddPart_odd187 hH0)
  have hV:Odd V:=hrO.mul ((odd_quadratic185 p hpO).mul (odd_quadratic185 q hqO))
  obtain ⟨_,hD,hDmod⟩:=carrier_unit187 r hr
  have hC:4*D=(r-1)*carrier152 r:=by dsimp[D];exact Nat.mul_div_cancel' hD
  have hSplit:2^g*oddPart187 H=H:=split2_187 H
  have hPow:4^g=4^k*4^(g-k):=by rw[←pow_add,Nat.add_sub_cancel' hg]
  have hPow2:(2^g)^2=4^g:=by rw[←pow_mul,mul_comm g 2,pow_mul];norm_num
  have hX:primX178 r p q=4^k*X0:=by
    have hE:H^2=4^g*(oddPart187 H)^2:=by
      calc
        H^2=(2^g*oddPart187 H)^2:=by rw[hSplit]
        _=4^g*(oddPart187 H)^2:=by rw[mul_pow,hPow2]
    change (p*q)^2*H^2=4^k*(4^(g-k)*U^2)
    rw[hE,hPow]
    dsimp[U]
    ring
  have hY:primY178 r p q k=4^k*Y0:=by
    have hE:primY178 r p q k=4^(k-1)*V^2*((r-1)*carrier152 r):=by dsimp[primY178,V];ring
    have hK:4^(k-1)*4=4^k:=by rw[←pow_succ,Nat.sub_add_cancel hk]
    rw[hE,←hC]
    change 4^(k-1)*V^2*(4*D)=4^k*(V^2*D)
    nlinarith only[congrArg (fun z:ℕ=>z*(V^2*D)) hK]
  have hU8:U^2%8=1:=odd_square_mod8_187 U hU
  have hV8:V^2%8=1:=odd_square_mod8_187 V hV
  have hXmod:X0%8=(if g=k then 1 else if g=k+1 then 4 else 0):=by
    dsimp[X0]
    rw[Nat.mul_mod,hU8,power4mod8_187]
    by_cases E:g=k
    · simp[E]
    · have hN:g-k≠0:=by omega
      by_cases F:g=k+1
      · have J:g-k=1:=by omega
        simp[E,F,J]
      · have J:g-k≠1:=by omega
        simp[E,F,hN,J]
  have hYmod:Y0%8=5:=by
    dsimp[Y0]
    rw[Nat.mul_mod,hV8,show D%8=5 from hDmod]
  exact ⟨hX,hY,hXmod,hYmod⟩

/-- At every balanced cancellation the quartic must carry at least
(3k+vp+vq+2)/2 binary valuation depth. In the first three depths
the smaller term is known, with a large explicit gap to the other. -/
theorem depth_gap187 (k a c A C vp vq g:ℕ)
    (hk:4 ≤ k)(hCount:a+c=k)(hAC:k+1≤ A+C)
    (hA:a≤ A)(hC:c≤ C)(hAz:A=0↔a=0)(hCz:C=0↔c=0)
    (hp:1 ≤ vp)(hq:1 ≤ vq)
    (hEqCase:1+k+C=k+vp+vq+A→k+C < g)
    (h0:g=k↔c=0)(h1:g=k+1↔a=0∧vp=1∧vq=1)
    (h2:g=k+2↔(c=2∧C=2)∨(a=0∧vp+vq=3)):
    (1+k+C=k+vp+vq+A→3*k+vp+vq+2 ≤ 2*g) ∧
    (g=k→1+k+C+k+2≤ k+vp+vq+A) ∧
    (g=k+1→k+vp+vq+A+k ≤ 1+k+C) ∧
    (g=k+2→(c=2∧C=2∧1+k+C+(k-2)≤ k+vp+vq+A)∨
      (a=0∧vp+vq=3∧k+vp+vq+A+(k-1)≤1+k+C)):=by
  refine ⟨?_,?_,?_,?_⟩
  · intro H
    have J:=hEqCase H
    omega
  · intro H
    have J:=h0.mp H
    have E:=hCz.mpr J
    omega
  · intro H
    obtain ⟨J,P,Q⟩:=h1.mp H
    have E:=hAz.mpr J
    omega
  · intro H
    rcases h2.mp H with H|H
    · exact Or.inl ⟨H.1,H.2,by omega⟩
    · have J:=hAz.mpr H.1
      exact Or.inr ⟨H.1,H.2,by omega⟩

private theorem pow_congr187 {a b c d e:ℕ}(H:a=2^d*b+c)(h:e ≤ d):
    a≡c [MOD 2^e]:=by
  rw[H]
  have D:2^e∣2^d*b:=dvd_mul_of_dvd_left (pow_dvd_pow 2 h) b
  simpa using (Nat.modEq_zero_iff_dvd.mpr D).add_right c

private theorem pow_sum_dvd187 {a b c d e:ℕ}(H:2^d*a=b+c)(h:e ≤ d):
    2^e∣b+c:=by
  rw[←H]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 2 h) a

private def BalanceRules187 (r p q m:ℕ):Prop :=
  let S:=m.primeFactors
  let k:=S.card
  let a:=count1185 S
  let c:=count3185 S
  let A:=minusEx185 S
  let C:=plusEx185 S
  let vp:=v2185 (p-1)
  let vq:=v2185 (q-1)
  let H:=primCarrier178 r
  let g:=v2185 H
  let X:=L184 r p q*pPlus174 S
  let Y:=R184 r p q*pMinus174 S
  let Z:=2*H
  let x:=1+k+C
  let y:=k+vp+vq+A
  let z:=1+g
  let D:=((r-1)*carrier152 r)/4
  let X0:=4^(g-k)*((p*q)*oddPart187 H)^2
  let Y0:=(r*((p^2+p+1)*(q^2+q+1)))^2*D
  m%8=5 ∧ a=count8187 S 1+count8187 S 5 ∧ c=count8187 S 3+count8187 S 7 ∧
  A≥a+count8187 S 1 ∧ C≥c+count8187 S 7 ∧
  Even (count8187 S 3+count8187 S 7) ∧ Odd (count8187 S 5+count8187 S 7) ∧
  Odd (count8187 S 1+count8187 S 7) ∧ k+1≤ A+C ∧
  (x < y → z=x ∧ oddPart187 X=2^(y-x)*oddPart187 Y+oddPart187 Z) ∧
  (y < x → z=y ∧ 2^(x-y)*oddPart187 X=oddPart187 Y+oddPart187 Z) ∧
  (x=y → x < z ∧ oddPart187 X=oddPart187 Y+2^(z-x)*oddPart187 Z ∧ 3*k+vp+vq+2 ≤ 2*g) ∧
  (g=k→x+k+2≤ y ∧ oddPart187 X≡oddPart187 Z [MOD 2^(k+2)]) ∧
  (g=k+1→y+k ≤ x ∧ 2^k∣oddPart187 Y+oddPart187 Z) ∧
  (g=k+2→(c=2∧C=2∧x+(k-2)≤ y∧oddPart187 X≡oddPart187 Z [MOD 2^(k-2)])∨
    (a=0∧vp+vq=3∧y+(k-1)≤ x∧2^(k-1)∣oddPart187 Y+oddPart187 Z)) ∧
  primX178 r p q=4^k*X0 ∧ primY178 r p q k=4^k*Y0 ∧
  X0%8=(if g=k then 1 else if g=k+1 then 4 else 0) ∧ Y0%8=5

theorem balance_rules187 {u r s p q m:ℕ}(hr:r.Prime)(hp:p.Prime)(hq:q.Prime)
    (hrp:r < p)(hpq:p < q)(hR:4096 ≤ r)(hs8:s%8=3)(hu:Odd u)(hm:1 < m)
    (he:∀ t∈m.primeFactors,m.factorization t=1)
    (hU:u=p^2*q^2*m)(hab:u+6=r^2*s)(hCard:4 ≤ m.primeFactors.card)
    (hDepth:DepthRules185 r p q m)(hMixed:MixedRules184 r p q m):
    BalanceRules187 r p q m:=by
  let S:=m.primeFactors
  let k:=S.card
  let a:=count1185 S
  let c:=count3185 S
  let A:=minusEx185 S
  let C:=plusEx185 S
  let vp:=v2185 (p-1)
  let vq:=v2185 (q-1)
  let H:=primCarrier178 r
  let g:=v2185 H
  let X:=L184 r p q*pPlus174 S
  let Y:=R184 r p q*pMinus174 S
  let Z:=2*H
  let x:=1+k+C
  let y:=k+vp+vq+A
  let z:=1+g
  have hm0:m≠0:=by omega
  have hrO:Odd r:=hr.odd_of_ne_two (by omega)
  have hpO:Odd p:=hp.odd_of_ne_two (by omega)
  have hqO:Odd q:=hq.odd_of_ne_two (by omega)
  have hOddM:Odd m:=hu.of_dvd_nat (by rw[hU];exact dvd_mul_left m _)
  have hOddT:∀ t∈S,Odd t:=fun t ht=>hOddM.of_dvd_nat (Nat.dvd_of_mem_primeFactors ht)
  have hT:∀ t∈S,2 ≤ t:=fun t ht=>(Nat.prime_of_mem_primeFactors ht).two_le
  obtain ⟨_,ha,hc,hCount,hA,hC,hAz,hCz,hVf,hVg,hVL,hVR,hg,h0,h1,h2,hCap⟩:=hDepth
  obtain ⟨hEq,_,_,_,_,_,_,_,hR16,_⟩:=hMixed
  change X=Y+Z at hEq
  change Even a at ha
  change Even c at hc
  change a+c=k at hCount
  change a ≤ A at hA
  change c ≤ C at hC
  change A=0↔a=0 at hAz
  change C=0↔c=0 at hCz
  change k ≤ g at hg
  change g=k↔c=0 at h0
  change g=k+1↔a=0∧vp=1∧vq=1 at h1
  change g=k+2↔(c=2∧C=2)∨(a=0∧vp+vq=3) at h2
  have hM8:=cofactor_mod8_187 hrO hpO hqO hs8 hU hab
  have hProd:pProd174 S=m:=product156 hm0 he
  have hPP:pProd174 S%8=5:=by rw[hProd,hM8]
  obtain ⟨hCount1,hCount3,hA1,hC7⟩:=support8_187 S (fun t ht=>⟨hT t ht,hOddT t ht⟩)
  obtain ⟨hEven37,hOdd57⟩:=product8_parity187 S hOddT hPP
  change a=count8187 S 1+count8187 S 5 at hCount1
  change c=count8187 S 3+count8187 S 7 at hCount3
  change a+count8187 S 1≤ A at hA1
  change c+count8187 S 7≤ C at hC7
  have hOdd17:Odd (count8187 S 1+count8187 S 7):=by
    apply Nat.odd_iff.mpr
    have E:=Nat.even_iff.mp ha
    have J:=Nat.odd_iff.mp hOdd57
    omega
  have hAC:k+1≤ A+C:=by
    have E:=Nat.odd_iff.mp hOdd17
    omega
  have hL:L184 r p q≠0:=by
    have hrP:0 < r:=hr.pos
    have hrM:0 < r-1:=by omega
    dsimp[L184];positivity
  have hR0:R184 r p q≠0:=by
    have hpp:0 < p:=hp.pos
    have hqq:0 < q:=hq.pos
    have hP:0 < p-1:=by omega
    have hQ:0 < q-1:=by omega
    dsimp[R184];positivity
  have hF0:pMinus174 S≠0:=Finset.prod_ne_zero_iff.mpr (fun t ht=>by have E:=hT t ht;omega)
  have hG0:pPlus174 S≠0:=Finset.prod_ne_zero_iff.mpr (fun t _=>by omega)
  have hH0:H≠0:=by dsimp[H,primCarrier178];positivity
  have hZ0:Z≠0:=mul_ne_zero (by decide) hH0
  change v2185 (pMinus174 S)=k+A at hVf
  change v2185 (pPlus174 S)=k+C at hVg
  change v2185 (L184 r p q)=1 at hVL
  change v2185 (R184 r p q)=vp+vq at hVR
  have hXv:v2185 X=x:=by
    change v2185 (L184 r p q*pPlus174 S)=1+k+C
    rw[v2_mul185 _ _ hL hG0,hVL,hVg]
    omega
  have hYv:v2185 Y=y:=by
    change v2185 (R184 r p q*pMinus174 S)=k+vp+vq+A
    rw[v2_mul185 _ _ hR0 hF0,hVR,hVf]
    omega
  have hZv:v2185 Z=z:=by
    change v2185 (2*H)=1+g
    rw[v2_mul185 _ _ (by decide) hH0,show v2185 2=1 from Nat.prime_two.factorization_self]
  have N:=normalized_difference187 (mul_ne_zero hL hG0) (mul_ne_zero hR0 hF0) hZ0 hEq
  dsimp only at N
  rw[hXv,hYv,hZv] at N
  have hpv:1 ≤ vp:=(adjacent185 (by omega:2 ≤ p) hpO).1
  have hqv:1 ≤ vq:=(adjacent185 (by omega:2 ≤ q) hqO).1
  have hBal (E:1+k+C=k+vp+vq+A):k+C < g:=by
    have J: x=y:=E
    have Q: x < z:=(N.2.2 J).1
    change 1+k+C < 1+g at Q
    omega
  have hK:4 ≤ k:=hCard
  have G:=depth_gap187 k a c A C vp vq g hK hCount hAC hA hC hAz hCz hpv hqv hBal h0 h1 h2
  have PP:=primitive_dyadic187 r p q k hR16 hrO hpO hqO (by omega) hg
  refine ⟨hM8,hCount1,hCount3,hA1,hC7,hEven37,hOdd57,hOdd17,hAC,N.1,N.2.1,?_,?_,?_,?_,PP⟩
  · intro E
    obtain ⟨J,Q⟩:=N.2.2 E
    exact ⟨J,Q,G.1 E⟩
  · intro E
    have J:x+k+2≤ y:=G.2.1 E
    have Q:x < y:=by omega
    have V:k+2≤ y-x:=by omega
    exact ⟨J,pow_congr187 (d:=y-x) (e:=k+2) (N.1 Q).2 V⟩
  · intro E
    have J:y+k≤ x:=G.2.2.1 E
    have Q:y < x:=by omega
    have V:k≤ x-y:=by omega
    exact ⟨J,pow_sum_dvd187 (d:=x-y) (e:=k) (N.2.1 Q).2 V⟩
  · intro E
    rcases G.2.2.2 E with J|J
    · have Q:x+(k-2)≤ y:=J.2.2
      have U:x < y:=by omega
      have V:k-2≤ y-x:=by omega
      exact Or.inl ⟨J.1,J.2.1,Q,pow_congr187 (d:=y-x) (e:=k-2) (N.1 U).2 V⟩
    · have Q:y+(k-1)≤ x:=J.2.2
      have U:y < x:=by omega
      have V:k-1≤ x-y:=by omega
      exact Or.inr ⟨J.1,J.2.1,Q,pow_sum_dvd187 (d:=x-y) (e:=k-1) (N.2.1 U).2 V⟩

/-- The two original fixed carriers admit an integral Bezout
identity with constant 348, so any shared prime is at most 29. -/
theorem carrier_sigma_gcd190 (r : ℕ) (hr : 1 ≤ r) :
    (carrier152 r).gcd (sigmaCarrier154 r) ∣ 348 := by
  let F := carrier152 r
  let C := sigmaCarrier154 r
  let d := F.gcd C
  have E : (13*r^2+91)*C =
      (13*r^3+6*r^2+38*r+33)*F+20*r*C+348 := by
    dsimp [F,C,carrier152,sigmaCarrier154]
    zify [hr]
    ring
  have hF : d ∣ F := Nat.gcd_dvd_left _ _
  have hC : d ∣ C := Nat.gcd_dvd_right _ _
  have hX : d ∣ (13*r^2+91)*C := dvd_mul_of_dvd_right hC _
  have hY : d ∣ (13*r^3+6*r^2+38*r+33)*F+20*r*C :=
    dvd_add (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right hC _)
  have H := Nat.dvd_sub hX hY
  rw [E,Nat.add_sub_cancel_left] at H
  exact H

/-- All cofactor primes lie strictly above the squared upper base.
This prerequisite also appears in the overlapping peer PR #400643.
Here it follows directly from the two-square totient moment. -/
theorem cofactor_above190 {r p q m B : ℕ}
    (hr : 4096 ≤ r) (hp : r < p) (hq : p < q) (hm : m ≠ 0)
    (hB : B < r) (he : ∀ t∈m.primeFactors,m.factorization t=1)
    (hPhi : (r-1)*(p*q)*m=beta154 r p q*m.totient+B) :
    ∀ t∈m.primeFactors, r < t := by
  let S := m.primeFactors
  let W := p*q
  let F := pMinus174 S
  have hF : 0 < F := by
    unfold F pMinus174
    exact Finset.prod_pos (fun t ht => by have I := (Nat.prime_of_mem_primeFactors ht).two_le; omega)
  have hE : beta154 r p q+r*(p+q-1)=r*W := by
    dsimp [beta154,W]
    zify [show 1≤p by omega,show 1≤q by omega,show 1≤p+q by omega]
    ring
  have hE1 : beta154 r p q+r ≤ r*W := by
    have H := Nat.mul_le_mul_left r (show 1≤p+q-1 by omega)
    rw [mul_one] at H
    omega
  have hE2 := Nat.mul_le_mul_right F hE1
  have hE3 := Nat.mul_le_mul_left r (show 1≤F by omega)
  have hEq : (r-1)*W*m=beta154 r p q*F+B := by
    have H := (squarefree_moments154 hm he).1
    rw [H] at hPhi
    exact hPhi
  have hlt : (r-1)*m < r*F := by
    by_contra! h
    have H := Nat.mul_le_mul_left W h
    dsimp [W] at H hEq hE2
    nlinarith only [H,hEq,hE2,hE3,hB]
  intro t ht
  by_contra! htr
  let U := S.erase t
  let M0 := pProd174 U
  let F0 := pMinus174 U
  have hT : 2 ≤ t := (Nat.prime_of_mem_primeFactors ht).two_le
  have hM : m=t*M0 := by
    rw [←product156 hm he]
    exact (Finset.mul_prod_erase S (fun x : ℕ => x) ht).symm
  have hP : F=(t-1)*F0 := (Finset.mul_prod_erase S (fun x : ℕ => x-1) ht).symm
  have hFM : F0≤M0 := Finset.prod_le_prod' (fun x hx=>Nat.sub_le x 1)
  have hA : r*(t-1) ≤ (r-1)*t := by
    zify [show 1≤t by omega,show 1≤r by omega] at *
    nlinarith only [htr]
  have h1 := Nat.mul_le_mul_left (r*(t-1)) hFM
  have h2 := Nat.mul_le_mul_right M0 hA
  rw [hM,hP] at hlt
  nlinarith only [h1,h2,hlt]

private theorem large_rad_prime190 {r p q m t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hrp : r<p) (hpq : p<q)
    (hm : m≠0) (hAll : ∀ v∈m.primeFactors, r<v)
    (ht : t.Prime) (hd : t∣(p*q)*m) : r<t := by
  rcases ht.dvd_mul.mp hd with hW|hM
  · rcases ht.dvd_mul.mp hW with hP|hQ
    · rcases (Nat.dvd_prime hp).mp hP with h|h
      · have := ht.two_le; omega
      · omega
    · rcases (Nat.dvd_prime hq).mp hQ with h|h
      · have := ht.two_le; omega
      · omega
  · exact hAll t (Nat.mem_primeFactors.mpr ⟨ht,hM,hm⟩)

private theorem cycles_coprime190 {r p q m B : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hrp : r<p) (hpq : p<q)
    (hm : m≠0) (hB0 : 0<B) (hBr : B<r)
    (hAll : ∀ t∈m.primeFactors,r<t)
    (hPhi : (r-1)*(p*q)*m=beta154 r p q*m.totient+B) :
    ((p*q)*m).Coprime (((p-1)*(q-1))*m.totient) := by
  by_contra! h
  obtain ⟨l,hl,hD,hP⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hLarge := large_rad_prime190 hp hq hrp hpq hm hAll hl hD
  have hA : l∣(r-1)*(p*q)*m := by
    simpa [mul_assoc] using dvd_mul_of_dvd_right hD (r-1)
  have hF : l∣beta154 r p q*m.totient := by
    unfold beta154
    simpa [mul_assoc] using dvd_mul_of_dvd_right hP r
  have H := Nat.dvd_sub hA hF
  rw [hPhi,Nat.add_sub_cancel_left] at H
  exact (not_le_of_gt (show B<l by omega)) (Nat.le_of_dvd hB0 H)

/-- The lower integer has exactly the two repeated primes in gcd(u,phi(u)),
and its squarefree radical is a cyclic number: its totient is coprime
to itself. -/
theorem radical_totient190 {u r p q m B : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hrp : r<p) (hpq : p<q)
    (hm : m≠0) (hcp : p.Coprime m) (hcq : q.Coprime m)
    (hB0 : 0<B) (hBr : B<r) (hAll : ∀ t∈m.primeFactors,r<t)
    (hU : u=p^2*q^2*m)
    (hPhi : (r-1)*(p*q)*m=beta154 r p q*m.totient+B) :
    ((p*q)*m).Coprime (((p*q)*m).totient) ∧ u.gcd u.totient=p*q := by
  let W := p*q
  let P := (p-1)*(q-1)
  have hC := cycles_coprime190 hp hq hrp hpq hm hB0 hBr hAll hPhi
  have hCM : W.Coprime m := Nat.Coprime.mul_left hcp hcq
  have hPQ : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hRad : (W*m).totient=P*m.totient := by
    rw [Nat.totient_mul hCM, Nat.totient_mul hPQ, Nat.totient_prime hp, Nat.totient_prime hq]
  have hUP : u.totient=W*(P*m.totient) := by
    rw [hU,Nat.totient_mul (Nat.Coprime.mul_left (hcp.pow_left 2) (hcq.pow_left 2)),
      Nat.totient_mul ((hPQ.pow_left 2).pow_right 2),Nat.totient_prime_pow hp (by decide:0<2),
      Nat.totient_prime_pow hq (by decide:0<2)]
    dsimp [W,P];ring
  have hUW : u=W*(W*m) := by rw [hU];dsimp [W];ring
  refine ⟨?_,?_⟩
  · rw [hRad]; exact hC
  · rw [hUP,hUW,Nat.gcd_mul_left]
    have H : (W*m).gcd (P*m.totient)=1 := hC
    rw [H,mul_one]

/-- Every prime above r dividing the smaller radical avoids the
product of predecessors, including the two distinguished primes. -/
theorem no_predecessor_edges190 {r p q m B : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hrp : r<p) (hpq : p<q)
    (hm : m≠0) (hB0 : 0<B) (hBr : B<r)
    (he : ∀ t∈m.primeFactors,m.factorization t=1)
    (hAll : ∀ t∈m.primeFactors,r<t)
    (hPhi : (r-1)*(p*q)*m=beta154 r p q*m.totient+B) :
    ∀ t∈insert p (insert q m.primeFactors),
      ∀ v∈insert p (insert q m.primeFactors), ¬t∣v-1 := by
  have hC := cycles_coprime190 hp hq hrp hpq hm hB0 hBr hAll hPhi
  let S := insert p (insert q m.primeFactors)
  have hT : ∀ t∈S, t.Prime ∧ t∣(p*q)*m := by
    intro t ht
    rcases Finset.mem_insert.mp ht with h|h
    · subst t
      exact ⟨hp,dvd_mul_of_dvd_left (dvd_mul_right p q) m⟩
    · rcases Finset.mem_insert.mp h with h|h
      · subst t
        exact ⟨hq,dvd_mul_of_dvd_left (dvd_mul_left q p) m⟩
      · exact ⟨Nat.prime_of_mem_primeFactors h,dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors h) _⟩
  have hV : ∀ v∈S, v-1∣((p-1)*(q-1))*m.totient := by
    intro v hv
    rcases Finset.mem_insert.mp hv with h|h
    · subst v
      exact dvd_mul_of_dvd_left (dvd_mul_right (p-1) (q-1)) _
    · rcases Finset.mem_insert.mp h with h|h
      · subst v
        exact dvd_mul_of_dvd_left (dvd_mul_left (q-1) (p-1)) _
      · rw [(squarefree_moments154 hm he).1]
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ h) _
  intro t ht v hv h
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨t,(hT t ht).1,(hT t ht).2,h.trans (hV v hv)⟩) hC

private theorem sigma_lower190 {u p q m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hcp : p.Coprime m) (hcq : q.Coprime m)
    (hU : u=p^2*q^2*m) :
    σ 1 u=((p^2+p+1)*(q^2+q+1))*σ 1 m := by
  have hS (t : ℕ) (ht : t.Prime) : σ 1 (t^2)=t^2+t+1 := by
    rw [sigma_one_apply_prime_pow ht]
    norm_num [Finset.sum_range_succ,pow_succ]
    ring
  have hPQ := (((Nat.coprime_primes hp hq).mpr hpq).pow_left 2).pow_right 2
  have hCM := Nat.Coprime.mul_left (hcp.pow_left 2) (hcq.pow_left 2)
  rw [hU,isMultiplicative_sigma.map_mul_of_coprime hCM,
    isMultiplicative_sigma.map_mul_of_coprime hPQ,hS p hp,hS q hq]

private theorem large_u_prime190 {u r p q m t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hrp : r<p) (hpq : p<q)
    (hm : m≠0) (hAll : ∀ v∈m.primeFactors,r<v)
    (hU : u=p^2*q^2*m) (ht : t.Prime) (hd : t∣u) : r<t := by
  have H : u=(p*q)^2*m := by rw [hU,mul_pow]
  rw [H] at hd
  apply large_rad_prime190 hp hq hrp hpq hm hAll ht
  rcases ht.dvd_mul.mp hd with hW|hM
  · exact dvd_mul_of_dvd_left (ht.dvd_of_dvd_pow hW) m
  · exact dvd_mul_of_dvd_right hM _

/-- Exact divisibility transfer to the second fixed carrier, for every
divisor of the smaller number. -/
theorem sigma_divisor190 {u r p q m : ℕ} (hr : r.Prime) (hp : p.Prime) (hq : q.Prime)
    (hrp : r<p) (hpq : p<q) (hm : m≠0)
    (hcp : p.Coprime m) (hcq : q.Coprime m)
    (hAll : ∀ t∈m.primeFactors,r<t) (hU : u=p^2*q^2*m)
    (hSig : gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r) :
    ∀ d : ℕ, d∣u → (d∣σ 1 u ↔ d∣sigmaCarrier154 r) := by
  have hCo : r.Coprime u := hr.coprime_iff_not_dvd.mpr (fun h =>
    (Nat.lt_irrefl r) (large_u_prime190 hp hq hrp hpq hm hAll hU hr h))
  have hSigma := sigma_lower190 hp hq hpq.ne hcp hcq hU
  have hId : r^2*σ 1 u=(r^2+r+1)*u+sigmaCarrier154 r := by
    rw [hSigma,hU]
    unfold gamma154 at hSig
    nlinarith only[hSig]
  intro d hd
  have hC : d.Coprime (r^2) := (hCo.pow_left 2).symm.coprime_dvd_left hd
  have hL : d∣(r^2+r+1)*u := dvd_mul_of_dvd_right hd _
  constructor
  · intro h
    have H := Nat.dvd_sub (dvd_mul_of_dvd_right h (r^2)) hL
    rw [hId,Nat.add_sub_cancel_left] at H
    exact H
  · intro h
    apply hC.dvd_mul_left.mp
    rw [hId]
    exact dvd_add hL h

/-- No distinguished squared prime divides the sigma carrier,
as the cubic and quartic carriers have gcd dividing 348. -/
private theorem repeated_sigma_coprime190 {r p q B : ℕ}
    (hr : 4096≤r) (hp : p.Prime) (hq : q.Prime) (hrp:r<p) (hpq:p<q)
    (hBM:B*(p*q)=carrier152 r) :
    (p^2*q^2).Coprime (sigmaCarrier154 r) := by
  have hP : p∣carrier152 r := by rw [←hBM]; exact dvd_mul_of_dvd_right (dvd_mul_right p q) _
  have hQ : q∣carrier152 r := by rw [←hBM]; exact dvd_mul_of_dvd_right (dvd_mul_left q p) _
  have H (t : ℕ) (ht : t.Prime) (hlt : 348<t) (h : t∣carrier152 r) : t.Coprime (sigmaCarrier154 r) := by
    apply ht.coprime_iff_not_dvd.mpr
    intro hd
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (by decide:0<348)
      ((Nat.dvd_gcd h hd).trans (carrier_sigma_gcd190 r (by omega))))
  exact Nat.Coprime.mul_left ((H p hp (by omega) hP).pow_left 2) ((H q hq (by omega) hQ).pow_left 2)

/-- The gcd(u,sigma(u)) is entirely in the squarefree cofactor, and
its exact value is the gcd of that cofactor with the fixed sigma carrier. -/
theorem sigma_gcd190 {u r p q m B : ℕ}
    (hr : r.Prime) (hR:4096≤r) (hp : p.Prime) (hq : q.Prime)
    (hrp:r<p) (hpq:p<q) (hm:m≠0) (hcp:p.Coprime m) (hcq:q.Coprime m)
    (hAll:∀ t∈m.primeFactors,r<t) (hU:u=p^2*q^2*m)
    (hBM:B*(p*q)=carrier152 r)
    (hSig:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r) :
    u.gcd (σ 1 u)=m.gcd (sigmaCarrier154 r) := by
  have hD := sigma_divisor190 hr hp hq hrp hpq hm hcp hcq hAll hU hSig
  have hG1 : u.gcd (σ 1 u)=u.gcd (sigmaCarrier154 r) := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((hD _ (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((hD _ (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _))
  rw [hG1]
  have hC := repeated_sigma_coprime190 hR hp hq hrp hpq hBM
  apply Nat.dvd_antisymm
  · have H := Nat.gcd_dvd_left u (sigmaCarrier154 r)
    have D := Nat.gcd_dvd_right u (sigmaCarrier154 r)
    have hCo := hC.symm.coprime_dvd_left D
    have H' : u.gcd (sigmaCarrier154 r) ∣ p^2*q^2*m := by rw [←hU]; exact H
    exact Nat.dvd_gcd (hCo.dvd_mul_left.mp H') D
  · apply Nat.dvd_gcd
    · exact (Nat.gcd_dvd_left m _).trans (by rw [hU]; exact dvd_mul_left _ _)
    · exact Nat.gcd_dvd_right _ _

private def BadSigma190 (u m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun t => t∣σ 1 u)

/-- At most three cofactor primes divide the entire divisor sum;
all the others avoid both square-prime cyclotomic factors and
every cofactor-prime successor. -/
theorem sigma_source_bound190 {u r p q m : ℕ}
    (hr : r.Prime) (hR:4096≤r) (hp:p.Prime) (hq:q.Prime)
    (hrp:r<p) (hpq:p<q) (hm:m≠0) (hcp:p.Coprime m) (hcq:q.Coprime m)
    (hAll:∀ t∈m.primeFactors,r<t) (hU:u=p^2*q^2*m)
    (hSig:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r) :
    (BadSigma190 u m).card≤3 := by
  let S := BadSigma190 u m
  let C := sigmaCarrier154 r
  have hC : 0<C := by dsimp [C,sigmaCarrier154]; positivity
  have hD := sigma_divisor190 hr hp hq hrp hpq hm hcp hcq hAll hU hSig
  have hSub : S⊆C.primeFactors := by
    intro t ht
    obtain ⟨ht1,ht2⟩ := Finset.mem_filter.mp ht
    have htu : t∣u := by rw [hU]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors ht1) _
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors ht1,(hD t htu).mp ht2,hC.ne'⟩
  have hProd : (∏ t∈S,t)∣C :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hSub).trans (Nat.prod_primeFactors_dvd C)
  have hLower : (r+2)^S.card≤∏ t∈S,t := by
    apply Finset.pow_card_le_prod
    intro t ht
    have hmem := (Finset.mem_filter.mp ht).1
    have hth := hAll t hmem
    have hrOdd := hr.odd_of_ne_two (by omega)
    have htOdd := (Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two (by omega)
    have E := Nat.odd_iff.mp hrOdd
    have F := Nat.odd_iff.mp htOdd
    omega
  have hUp : C < (r+2)^4 := by
    have E : (r+2)^4=C+(7*r^3+21*r^2+26*r+10) := by dsimp [C,sigmaCarrier154];ring
    omega
  by_contra! h
  have h1 := Nat.pow_le_pow_right (show 0<r+2 by omega) (show 4≤S.card from h)
  exact (not_le_of_gt hUp) (h1.trans (hLower.trans (Nat.le_of_dvd hC hProd)))

/-- The bad sources of all successor-divisibility edges lie in the same
at-most-three-element set. -/
theorem successor_sources190 {u r p q m : ℕ}
    (hr : r.Prime) (hR:4096≤r) (hp:p.Prime) (hq:q.Prime)
    (hrp:r<p) (hpq:p<q) (hm:m≠0) (hcp:p.Coprime m) (hcq:q.Coprime m)
    (he : ∀ t∈m.primeFactors,m.factorization t=1)
    (hAll:∀ t∈m.primeFactors,r<t) (hU:u=p^2*q^2*m)
    (hSig:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r) :
    ∀ V : Finset ℕ, V⊆m.primeFactors →
      (∀ t∈V, ∃ v∈m.primeFactors, t∣v+1) → V.card≤3 := by
  intro V hV hEdges
  have hS := sigma_source_bound190 hr hR hp hq hrp hpq hm hcp hcq hAll hU hSig
  apply (Finset.card_le_card (show V⊆BadSigma190 u m from ?_)).trans hS
  intro t ht
  obtain ⟨v,hv,hd⟩ := hEdges t ht
  have hSigM : v+1∣σ 1 m := by
    rw [(squarefree_moments154 hm he).2]
    exact Finset.dvd_prod_of_mem _ hv
  have hSigU : v+1∣σ 1 u := by
    rw [sigma_lower190 hp hq hpq.ne hcp hcq hU]
    exact dvd_mul_of_dvd_right hSigM _
  exact Finset.mem_filter.mpr ⟨hV ht,hd.trans hSigU⟩

/-- A second integral Bezout identity: the cyclotomic coefficient
and the sigma carrier have common divisor at most four. -/
theorem sigma_coefficient_gcd190 (r : ℕ) :
    (r^2+r+1).gcd (sigmaCarrier154 r) ∣ 4 := by
  let D := r^2+r+1
  let C := sigmaCarrier154 r
  let d := D.gcd C
  have E : (r^3+2*r+4)*D=r*C+4 := by dsimp [D,C,sigmaCarrier154];ring
  have H := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left D C) (r^3+2*r+4))
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right D C) r)
  rw [E,Nat.add_sub_cancel_left] at H
  exact H

private theorem cofactor_exact_once190 {u p q m t : ℕ}
    (ht:t∈m.primeFactors)(hm:m≠0)
    (he:∀ v∈m.primeFactors,m.factorization v=1)
    (hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m) :
    t∣u ∧ ¬t^2∣u := by
  have hPrime := Nat.prime_of_mem_primeFactors ht
  have hd := Nat.dvd_of_mem_primeFactors ht
  have hP : t.Coprime p := (hcp.coprime_dvd_right hd).symm
  have hQ : t.Coprime q := (hcq.coprime_dvd_right hd).symm
  have hT : (t^2).Coprime (p^2*q^2) := Nat.Coprime.mul_right ((hP.pow_left 2).pow_right 2) ((hQ.pow_left 2).pow_right 2)
  rw [hU]
  refine ⟨dvd_mul_of_dvd_right hd _,?_⟩
  intro H
  have D:=hT.dvd_mul_left.mp H
  have I : 2 ≤ m.factorization t :=(hPrime.pow_dvd_iff_le_factorization hm).mp D
  rw [he t ht] at I
  omega

/-- At each cofactor prime carrying two or more sigma factors,
the carrier itself has exactly one copy of that prime. Its normalized
unit fixes a residue of u/t. -/
theorem repeated_successor_unit190 {u r p q m t : ℕ}
    (hr:r.Prime)(hR:4096≤r)(hp:p.Prime)(hq:q.Prime)(hrp:r<p)(hpq:p<q)
    (hm:m≠0)(he:∀ v∈m.primeFactors,m.factorization v=1)
    (hcp:p.Coprime m)(hcq:q.Coprime m)(hAll:∀ v∈m.primeFactors,r<v)
    (hU:u=p^2*q^2*m)(ht:t∈m.primeFactors)
    (hSig:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r) :
    t^2∣σ 1 u →
    t∣sigmaCarrier154 r ∧ ¬t^2∣sigmaCarrier154 r ∧
    t ∣ (r^2+r+1)*(u/t)+(sigmaCarrier154 r)/t := by
  intro hS
  have hT:=Nat.prime_of_mem_primeFactors ht
  have ⟨htu,hn⟩:=cofactor_exact_once190 ht hm he hcp hcq hU
  have hd: t∣σ 1 u := (dvd_pow_self t (by decide:2≠0)).trans hS
  have hC := (sigma_divisor190 hr hp hq hrp hpq hm hcp hcq hAll hU hSig t htu).mp hd
  have hNew := sigma_lower190 hp hq hpq.ne hcp hcq hU
  have hId : r^2*σ 1 u=(r^2+r+1)*u+sigmaCarrier154 r := by
    rw [hNew,hU]
    unfold gamma154 at hSig
    nlinarith only[hSig]
  have hCo : t.Coprime (r^2+r+1) := hT.coprime_iff_not_dvd.mpr (fun h =>
    (not_le_of_gt (show 4<t by have := hAll t ht;omega))
      (Nat.le_of_dvd (by decide:0<4) ((Nat.dvd_gcd h hC).trans (sigma_coefficient_gcd190 r))))
  have hL : t^2∣(r^2+r+1)*u+sigmaCarrier154 r := by
    rw [←hId]; exact dvd_mul_of_dvd_right hS _
  refine ⟨hC,?_,?_⟩
  · intro hCC
    have H:=Nat.dvd_sub hL hCC
    rw [Nat.add_sub_cancel] at H
    exact hn ((hCo.pow_left 2).dvd_mul_left.mp H)
  · have E1:t*(u/t)=u := by rw [mul_comm,Nat.div_mul_cancel htu]
    have E2:t*((sigmaCarrier154 r)/t)=sigmaCarrier154 r := by rw [mul_comm,Nat.div_mul_cancel hC]
    have E:t*((r^2+r+1)*(u/t)+(sigmaCarrier154 r)/t) =
        (r^2+r+1)*u+sigmaCarrier154 r := by nlinarith only[congrArg (fun x:ℕ=>(r^2+r+1)*x) E1,E2]
    rw [←E,pow_two] at hL
    exact (Nat.mul_dvd_mul_iff_left hT.pos).mp hL

/-- When the carrier contains a square at a cofactor prime t,
no two distinct cofactor successors can both be divisible by t. -/
theorem successor_single190 {u r p q m t v w : ℕ}
    (hr:r.Prime)(hR:4096≤r)(hp:p.Prime)(hq:q.Prime)(hrp:r<p)(hpq:p<q)
    (hm:m≠0)(he:∀ z∈m.primeFactors,m.factorization z=1)
    (hcp:p.Coprime m)(hcq:q.Coprime m)(hAll:∀ z∈m.primeFactors,r<z)
    (hU:u=p^2*q^2*m)(ht:t∈m.primeFactors)
    (hSig:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r)
    (hC:t^2∣sigmaCarrier154 r)(hv:v∈m.primeFactors)(hw:w∈m.primeFactors)
    (hvw:v≠w)(hTV:t∣v+1)(hTW:t∣w+1) : False := by
  have hSub : ({v,w}:Finset ℕ)⊆m.primeFactors := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with h|h
    · simpa [h] using hv
    · simpa [h] using hw
  have hD : ((v+1)*(w+1))∣σ 1 m := by
    rw [(squarefree_moments154 hm he).2]
    have I:=Finset.prod_dvd_prod_of_subset ({v,w}:Finset ℕ) m.primeFactors (fun z:ℕ=>z+1) hSub
    simpa [Finset.prod_insert,hvw] using I
  have hD2 : t^2∣σ 1 m := (show t^2∣(v+1)*(w+1) by rw [pow_two];exact Nat.mul_dvd_mul hTV hTW).trans hD
  have hD3 : t^2∣σ 1 u := by rw [sigma_lower190 hp hq hpq.ne hcp hcq hU];exact dvd_mul_of_dvd_right hD2 _
  exact (repeated_successor_unit190 hr hR hp hq hrp hpq hm he hcp hcq hAll hU ht hSig hD3).2.1 hC

/-- The factor set and squarefree radical are explicit in this sector. -/
theorem radical_product190 {u p q m : ℕ} (hp:p.Prime)(hq:q.Prime)(hpq:p≠q)
    (hm:m≠0)(he:∀ t∈m.primeFactors,m.factorization t=1)
    (hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m) :
    u.primeFactors=insert p (insert q m.primeFactors) ∧
    (∏ t∈u.primeFactors,t)=(p*q)*m := by
  have E : u.primeFactors=insert p (insert q m.primeFactors) := by
    rw [hU,Nat.primeFactors_mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)) hm,
      Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Nat.primeFactors_pow p (by decide:2≠0),Nat.primeFactors_pow q (by decide:2≠0),
      hp.primeFactors,hq.primeFactors,Finset.union_assoc]
    simp [Finset.insert_comm]
  have hpn : p∉m.primeFactors := fun h => (hp.coprime_iff_not_dvd.mp hcp) (Nat.dvd_of_mem_primeFactors h)
  have hqn : q∉m.primeFactors := fun h => (hq.coprime_iff_not_dvd.mp hcq) (Nat.dvd_of_mem_primeFactors h)
  have hpqn : p∉insert q m.primeFactors := by simp [hpq,hpn]
  refine ⟨E,?_⟩
  rw [E,Finset.prod_insert hpqn,Finset.prod_insert hqn,product156 hm he]
  ring

/-- All the cofactor factors are larger than r, the lower radical is a
cyclic number, and the two divisor-function gcds and successor-edge
budget are exact. No predecessor edges occur; only at most three
cofactor primes can be source vertices of successor-divisibility edges.
Two outgoing edges additionally force a simple carrier prime. -/
private def SupportRules190 (u r p q m : ℕ) : Prop :=
  (∀ t∈m.primeFactors,r<t) ∧
  u.primeFactors=insert p (insert q m.primeFactors) ∧
  (∏ t∈u.primeFactors,t)=(p*q)*m ∧
  ((p*q)*m).Coprime (((p*q)*m).totient) ∧ u.gcd u.totient=p*q ∧
  u.gcd (σ 1 u)=m.gcd (sigmaCarrier154 r) ∧
  (∀ t∈u.primeFactors,∀ v∈u.primeFactors,¬t∣v-1) ∧
  (BadSigma190 u m).card≤3 ∧
  (∀ V:Finset ℕ,V⊆m.primeFactors→(∀ t∈V,∃ v∈m.primeFactors,t∣v+1)→V.card≤3) ∧
  (∀ t∈m.primeFactors,t^2∣σ 1 u →
    t∣sigmaCarrier154 r ∧ ¬t^2∣sigmaCarrier154 r ∧
    t ∣ (r^2+r+1)*(u/t)+(sigmaCarrier154 r)/t) ∧
  (∀ t∈m.primeFactors,∀ v∈m.primeFactors,∀ w∈m.primeFactors,
    v≠w→t^2∣sigmaCarrier154 r→t∣v+1→t∣w+1→False)

theorem support_rules190 {u r p q m B : ℕ}
    (hr:r.Prime)(hR:4096≤r)(hp:p.Prime)(hq:q.Prime)(hrp:r<p)(hpq:p<q)
    (hm:m≠0)(he:∀ t∈m.primeFactors,m.factorization t=1)
    (hcp:p.Coprime m)(hcq:q.Coprime m)
    (hB0:0<B)(hBr:B<r)(hBM:B*(p*q)=carrier152 r)(hU:u=p^2*q^2*m)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hSig:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r) :
    SupportRules190 u r p q m := by
  have hAll := cofactor_above190 hR hrp hpq hm hBr he hPhi
  have ⟨hFac,hRad⟩:=radical_product190 hp hq hpq.ne hm he hcp hcq hU
  have ⟨hCo,hPhiG⟩:=radical_totient190 hp hq hrp hpq hm hcp hcq hB0 hBr hAll hU hPhi
  have hG:=sigma_gcd190 hr hR hp hq hrp hpq hm hcp hcq hAll hU hBM hSig
  have hNo:=no_predecessor_edges190 hp hq hrp hpq hm hB0 hBr he hAll hPhi
  rw [←hFac] at hNo
  refine ⟨hAll,hFac,hRad,hCo,hPhiG,hG,hNo,
    sigma_source_bound190 hr hR hp hq hrp hpq hm hcp hcq hAll hU hSig,
    successor_sources190 hr hR hp hq hrp hpq hm hcp hcq he hAll hU hSig,?_,?_⟩
  · intro t ht
    exact repeated_successor_unit190 hr hR hp hq hrp hpq hm he hcp hcq hAll hU ht hSig
  · intro t ht v hv w hw hvw hC htV htW
    exact successor_single190 hr hR hp hq hrp hpq hm he hcp hcq hAll hU ht hSig hC hv hw hvw htV htW

/-- A squarefree prime consumes at least 1/t² of the total normalized
product defect. The inequality is exact and uses no asymptotic model. -/
private theorem squarefree_loss192 {m t:ℕ}(hm:m≠0)
    (he:∀ v∈m.primeFactors,m.factorization v=1)(ht:t∈m.primeFactors) :
    t^2*(m.totient*σ 1 m)+m^2 ≤ t^2*m^2 := by
  let S:=m.primeFactors.erase t
  let A:=∏ v∈S,(v-1)*(v+1)
  let M:=∏ v∈S,v
  have hT:1 ≤ t:=(Nat.prime_of_mem_primeFactors ht).one_lt.le
  have hM : m=t*M := by
    rw [←product156 hm he,←Finset.prod_erase_mul _ _ ht]
    dsimp [M,S]
    ring
  have hA : m.totient*σ 1 m=(t-1)*(t+1)*A := by
    rw [(squarefree_moments154 hm he).1,(squarefree_moments154 hm he).2,
      ←Finset.prod_mul_distrib,←Finset.prod_erase_mul _ _ ht]
    dsimp [A,S]
    ring
  have hL : A ≤ M^2 := by
    dsimp [A,M]
    rw [pow_two,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro v hv
    have hV:1 ≤ v:=(Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hv)).one_lt.le
    zify [hV]
    nlinarith
  have E:(t-1)*(t+1)+1=t^2 := by zify [hT];ring
  have I:=Nat.mul_le_mul_left ((t-1)*(t+1)) hL
  have J:(t-1)*(t+1)*M^2+M^2=t^2*M^2 := by
    calc
      _=((t-1)*(t+1)+1)*M^2 := by ring
      _=_ := by rw [E]
  have L:m.totient*σ 1 m+M^2 ≤ m^2 := by rw [hA,hM]; nlinarith only[I,J]
  have F:=Nat.mul_le_mul_left (t^2) L
  rw [hM] at F ⊢
  nlinarith only[F]

private theorem squared_prime_loss192 {p:ℕ}(hp:p.Prime):
    p*(p-1)*(p^2+p+1) ≤ p^4 := by
  zify [hp.one_lt.le]
  nlinarith

theorem lower_loss192 {u p q m t:ℕ}
    (hp:p.Prime)(hq:q.Prime)(hpq:p≠q)(hm:m≠0)
    (hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m)
    (he:∀ v∈m.primeFactors,m.factorization v=1)(ht:t∈m.primeFactors):
    t^2*(u.totient*σ 1 u)+u^2 ≤ t^2*u^2 := by
  have hPQ : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have P:u.totient=(p*q)*((p-1)*(q-1)*m.totient) := by
    rw [hU,Nat.totient_mul (Nat.Coprime.mul_left (hcp.pow_left 2) (hcq.pow_left 2)),
      Nat.totient_mul ((hPQ.pow_left 2).pow_right 2),Nat.totient_prime_pow hp (by decide:0 < 2),
      Nat.totient_prime_pow hq (by decide:0 < 2)]
    ring
  have Z:=sigma_lower190 hp hq hpq hcp hcq hU
  have E:u.totient*σ 1 u=
      (p*(p-1)*(p^2+p+1))*(q*(q-1)*(q^2+q+1))*(m.totient*σ 1 m) := by
    rw [P,Z];ring
  have C:=Nat.mul_le_mul (squared_prime_loss192 hp) (squared_prime_loss192 hq)
  have L:=Nat.mul_le_mul_right (m.totient*σ 1 m) C
  rw [←E] at L
  have I := Nat.mul_le_mul_left (t^2) L
  have J := Nat.mul_le_mul_left (p^4*q^4) (squarefree_loss192 hm he ht)
  have hU2:u^2=p^4*q^4*m^2 := by rw [hU];ring
  rw [hU2]
  nlinarith only[I,J]

/-- The normalized product loss has a closed integer numerator.
The strictly positive remainder is much smaller than u² in the
ordered large-base branch. -/
private theorem defect_identity192 {u r p q m B:ℕ}
    (hr:1 ≤ r)(hp:p.Prime)(hq:q.Prime)(hpq:p≠q)
    (hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m)
    (hBM:B*(p*q)=carrier152 r)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hSig:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    r^3*(u.totient*σ 1 u)+u^2+
      4*(r^3+2*r^2+3*r+3)*u+carrier152 r*sigmaCarrier154 r=r^3*u^2 := by
  let F:=carrier152 r
  let C:=sigmaCarrier154 r
  let D:=r^2+r+1
  have hPQ : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have P:u.totient=(p*q)*((p-1)*(q-1)*m.totient) := by
    rw [hU,Nat.totient_mul (Nat.Coprime.mul_left (hcp.pow_left 2) (hcq.pow_left 2)),
      Nat.totient_mul ((hPQ.pow_left 2).pow_right 2),Nat.totient_prime_pow hp (by decide:0 < 2),
      Nat.totient_prime_pow hq (by decide:0 < 2)]
    ring
  have A:r*u.totient+F=(r-1)*u := by
    rw [P,hU]
    have K:=congrArg (fun x:ℕ=>(p*q)*x) hPhi
    dsimp [F,beta154] at *
    nlinarith only[K,hBM]
  have S:r^2*σ 1 u=D*u+C := by
    rw [sigma_lower190 hp hq hpq hcp hcq hU,hU]
    dsimp [D,C,gamma154] at *
    nlinarith only[hSig]
  have K:r^3*(u.totient*σ 1 u)+F*(D*u+C)=(r-1)*u*(D*u+C) := by
    calc
      _=(r*u.totient+F)*(r^2*σ 1 u) := by rw [←S];ring
      _=_ := by rw [A,S]
  have E1:(r-1)*D+1=r^3 := by dsimp [D];zify [hr];ring
  have E2:F*D=(r-1)*C+4*(r^3+2*r^2+3*r+3) := by
    dsimp [F,D,C,carrier152,sigmaCarrier154]
    zify [hr]
    ring
  have L1:=congrArg (fun x:ℕ=>x*u^2) E1
  have L2:=congrArg (fun x:ℕ=>x*u) E2
  change r^3*(u.totient*σ 1 u)+u^2+
      4*(r^3+2*r^2+3*r+3)*u+F*C=r^3*u^2
  nlinarith only[K,L1,L2]

/-- Integrality strengthens the pointwise lower bound to t² ≥ r³,
once the squarefree cofactor has at least three prime factors.
No real-number approximation or bound on the number of factors is used. -/
theorem integral_cofactor192 {u r p q m B t:ℕ}
    (hR:4096 ≤ r)(hp:p.Prime)(hq:q.Prime)(hrp:r < p)(hpq:p < q)
    (hm:m≠0)(hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m)
    (he:∀ v∈m.primeFactors,m.factorization v=1)(ht:t∈m.primeFactors)
    (hAll:∀ v∈m.primeFactors,r < v)(hCard:3 ≤ m.primeFactors.card)
    (hBM:B*(p*q)=carrier152 r)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hSig:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    r^3 ≤ t^2 := by
  have hrPos : 0 < r := by omega
  have hpPos := hp.pos
  let G:=4*(r^3+2*r^2+3*r+3)
  let F:=carrier152 r
  let C:=sigmaCarrier154 r
  have D:=defect_identity192 (show 1 ≤ r by omega) hp hq hpq.ne hcp hcq hU hBM hPhi hSig
  change r^3*(u.totient*σ 1 u)+u^2+G*u+F*C=r^3*u^2 at D
  have L:=lower_loss192 hp hq hpq.ne hm hcp hcq hU he ht
  have hM : r^3 ≤ m := by
    have H := Finset.pow_card_le_prod m.primeFactors (fun v:ℕ=>v) r
      (fun v hv=>(hAll v hv).le)
    rw [product156 hm he] at H
    exact (Nat.pow_le_pow_right (show 0 < r by omega) hCard).trans H
  have hP:r^2 < p^2 := Nat.pow_lt_pow_left hrp (by decide:2≠0)
  have hQ:r^2 < q^2 := Nat.pow_lt_pow_left (hrp.trans hpq) (by decide:2≠0)
  have hPQ:r^4 < p^2*q^2 := by
    have H:=Nat.mul_lt_mul_of_pos_right hP (show 0 < r^2 by positivity)
    have I:=Nat.mul_lt_mul_of_pos_left hQ (show 0 < p^2 by positivity)
    nlinarith only[H,I]
  have hUlow:r^7 < u := by
    rw [hU]
    have H:=Nat.mul_lt_mul_of_pos_right hPQ (show 0 < r^3 by positivity)
    have I:=Nat.mul_le_mul_left (p^2*q^2) hM
    nlinarith only[H,I]
  have hPos:0 < u := by omega
  have hF : F < r^3 := (carrier_bound158 hR).2
  have hC : C < 2*r^4 := (sigmaCarrier_bound156 hR).2
  have hCP:0 < C := (sigmaCarrier_bound156 hR).1
  have h1:=Nat.mul_le_mul_right r hR
  have h2:=Nat.mul_le_mul_right (r^2) hR
  have hG:G < 8*r^3 := by dsimp [G];nlinarith only[h1,h2,hR]
  have hG1:=Nat.mul_lt_mul_of_pos_left hG (show 0 < r^3 by positivity)
  have hG2:=Nat.mul_le_mul_right (r^6) (show 16 ≤ r by omega)
  have hGbound:2*r^3*G < u := by nlinarith only[hG1,hG2,hUlow]
  have hGmul:=Nat.mul_lt_mul_of_pos_right hGbound hPos
  have hFC: F*C < 2*r^7 := by
    have H:=Nat.mul_lt_mul_of_pos_right hF hCP
    have I:=Nat.mul_lt_mul_of_pos_left hC (show 0 < r^3 by positivity)
    nlinarith only[H,I]
  have K:=Nat.mul_lt_mul_of_pos_left hFC (show 0 < 2*r^3 by positivity)
  have h4:4 ≤ r^4 := by
    have I:=Nat.pow_le_pow_left (show 2 ≤ r by omega) 4
    norm_num at I
    omega
  have K2:=Nat.mul_le_mul_right (r^10) h4
  have K3:=Nat.mul_lt_mul_of_pos_right hUlow (show 0 < r^7 by positivity)
  have K4:=Nat.mul_lt_mul_of_pos_left hUlow hPos
  have hE : r^3*(G*u+F*C) < u^2 := by nlinarith only[hGmul,K,K2,K3,K4]
  by_contra! h
  have hT : t^2 ≤ r^3 := h.le
  have E:=Nat.mul_le_mul_left (r^3) L
  have J:=congrArg (fun x:ℕ=>t^2*x) D
  have I:=Nat.mul_le_mul_right (G*u+F*C) hT
  have K:=Nat.mul_le_mul_right (u^2) (show t^2+1 ≤ r^3 by omega)
  nlinarith only[E,J,I,K,hE]

/-- At most two of the large cofactor primes divide the sigma carrier,
even with multiplicities. In particular a square bad carrier prime
leaves room for no other bad cofactor prime. -/
theorem integral_three_excluded192 {r a b c:ℕ}(hr:4096 ≤ r)
    (ha:r^3 ≤ a^2)(hb:r^3 ≤ b^2)(hc:r^3 ≤ c^2) :
    ¬a*b*c∣sigmaCarrier154 r := by
  intro h
  have hD:=Nat.le_of_dvd (sigmaCarrier_bound156 hr).1 h
  have hD2:=Nat.pow_le_pow_left hD 2
  have hC2:=Nat.pow_lt_pow_left (sigmaCarrier_bound156 hr).2 (by decide:2≠0)
  have X:=Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  have Y:=Nat.mul_le_mul_right (r^8) (show 4 ≤ r by omega)
  nlinarith only[hD2,hC2,X,Y]


theorem carrier_bad_count192 {r m:ℕ}(hr:4096 ≤ r)
    (H:∀ t∈m.primeFactors,r^3 ≤ t^2):
    (m.primeFactors.filter fun t=>t∣sigmaCarrier154 r).card ≤ 2 := by
  let S:=m.primeFactors.filter fun t=>t∣sigmaCarrier154 r
  by_contra! h
  change 2 < S.card at h
  have hS:3 ≤ S.card := by omega
  obtain ⟨V,hV,hVC⟩:=Finset.exists_subset_card_eq hS
  obtain ⟨a,b,c,hab,hac,hbc,hABC⟩:=Finset.card_eq_three.mp hVC
  subst V
  have ha:=Finset.mem_filter.mp (hV (by simp : a∈({a,b,c}:Finset ℕ)))
  have hb:=Finset.mem_filter.mp (hV (by simp : b∈({a,b,c}:Finset ℕ)))
  have hc:=Finset.mem_filter.mp (hV (by simp : c∈({a,b,c}:Finset ℕ)))
  have hAB : a.Coprime b := (Nat.coprime_primes
    (Nat.prime_of_mem_primeFactors ha.1) (Nat.prime_of_mem_primeFactors hb.1)).mpr hab
  have hAC : a.Coprime c := (Nat.coprime_primes
    (Nat.prime_of_mem_primeFactors ha.1) (Nat.prime_of_mem_primeFactors hc.1)).mpr hac
  have hBC : b.Coprime c := (Nat.coprime_primes
    (Nat.prime_of_mem_primeFactors hb.1) (Nat.prime_of_mem_primeFactors hc.1)).mpr hbc
  exact integral_three_excluded192 hr (H a ha.1) (H b hb.1) (H c hc.1)
    ((Nat.Coprime.mul_left hAC hBC).mul_dvd_of_dvd_of_dvd
      (hAB.mul_dvd_of_dvd_of_dvd ha.2 hb.2) hc.2)

private def DefectRules192 (u r m:ℕ):Prop :=
  (∀ t∈m.primeFactors,r^3 ≤ t^2) ∧
  (m.primeFactors.filter fun t=>t∣sigmaCarrier154 r).card ≤ 2 ∧
  (∀ a∈m.primeFactors,∀ b∈m.primeFactors,∀ c∈m.primeFactors,
    ¬a*b*c∣sigmaCarrier154 r) ∧
  (∀ t∈m.primeFactors, t^2∣sigmaCarrier154 r→
    ∀ v∈m.primeFactors,v≠t→¬v∣sigmaCarrier154 r)

theorem defect_rules192 {u r p q m B:ℕ}
    (hR:4096 ≤ r)(hp:p.Prime)(hq:q.Prime)(hrp:r < p)(hpq:p < q)
    (hm:m≠0)(hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m)
    (he:∀ v∈m.primeFactors,m.factorization v=1)
    (hAll:∀ v∈m.primeFactors,r < v)(hCard:3 ≤ m.primeFactors.card)
    (hBM:B*(p*q)=carrier152 r)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hSig:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r) :
    DefectRules192 u r m := by
  have H : ∀ t∈m.primeFactors, r^3 ≤ t^2 := by
    intro t ht
    exact integral_cofactor192 hR hp hq hrp hpq hm hcp hcq hU he ht hAll hCard hBM hPhi hSig
  refine ⟨H,carrier_bad_count192 hR H,fun a ha b hb c hc=>integral_three_excluded192 hR (H a ha) (H b hb) (H c hc),?_⟩
  intro t ht hs v hv hvt hd
  have hT:=Nat.prime_of_mem_primeFactors ht
  have hV:=Nat.prime_of_mem_primeFactors hv
  have hCo: (t^2).Coprime v:=((Nat.coprime_primes hT hV).mpr hvt.symm).pow_left 2
  have hProd:=hCo.mul_dvd_of_dvd_of_dvd hs hd
  apply integral_three_excluded192 hR (H t ht) (H t ht) (H v hv)
  simpa [pow_two] using hProd

/-- For a collection of losses in [0,1], the product deficit is
bounded above by the sum, and the product times one plus the sum
is at most one. These two inequalities allow a Cauchy bound. -/
private theorem prod_loss193 (S:Finset ℕ)(f:ℕ→ℚ)
    (h:∀ t∈S,0 ≤ f t ∧ f t ≤ 1) :
    0 ≤ (∏ t∈S,(1-f t)) ∧
    0 ≤ (∑ t∈S,f t) ∧
    1-(∏ t∈S,(1-f t)) ≤ (∑ t∈S,f t) ∧
    (∏ t∈S,(1-f t))*(1+∑ t∈S,f t) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S ht ih =>
    obtain ⟨hP,hQ,hL,hU⟩:=ih (fun v hv=>h v (Finset.mem_insert_of_mem hv))
    obtain ⟨hx0,hx1⟩:=h t (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert ht,Finset.sum_insert ht]
    let P:ℚ:=∏ v∈S,(1-f v)
    let Q:ℚ:=∑ v∈S,f v
    let x:=f t
    change 0 ≤ (1-x)*P ∧ 0 ≤ x+Q ∧ 1-(1-x)*P ≤ x+Q ∧
      (1-x)*P*(1+(x+Q)) ≤ 1
    change 0 ≤ P at hP
    change 0 ≤ Q at hQ
    change 1-P ≤ Q at hL
    change P*(1+Q) ≤ 1 at hU
    change 0 ≤ x at hx0
    change x ≤ 1 at hx1
    have hP1:P ≤ 1 := by
      have E:=mul_nonneg hP hQ
      nlinarith only[hU,E]
    refine ⟨mul_nonneg (by linarith) hP,add_nonneg hx0 hQ,?_,?_⟩
    · have hXP:=mul_le_mul_of_nonneg_left hP1 hx0
      nlinarith only[hXP,hL]
    · have E1:=mul_nonneg (mul_nonneg hx0 hP) hQ
      have E2:=mul_nonneg hP (sq_nonneg x)
      nlinarith only[hU,E1,E2]

private def inv193 (t:ℕ):ℚ:=1/(t:ℚ)

private theorem inv_bounds193 {t:ℕ}(ht:t.Prime):
    0 ≤ inv193 t ∧ inv193 t ≤ 1 := by
  have P:0 < (t:ℚ):=by exact_mod_cast ht.pos
  have H:1 ≤ (t:ℚ):=by exact_mod_cast ht.one_lt.le
  unfold inv193
  refine ⟨by positivity,?_⟩
  apply (div_le_iff₀ P).mpr
  simpa using H

/-- Rationalized squarefree predecessor and successor products. -/
private theorem normalized_products193 {m:ℕ}(hm:m≠0)
    (he:∀ t∈m.primeFactors,m.factorization t=1):
    (∏ t∈m.primeFactors,(1-inv193 t))=((m.totient:ℚ)/(m:ℚ)) ∧
    (∏ t∈m.primeFactors,(1+inv193 t))=((σ 1 m:ℕ):ℚ)/(m:ℚ) := by
  have hProd:=product156 hm he
  have hPhi: m.totient=∏ t∈m.primeFactors,(t-1):=(squarefree_moments154 hm he).1
  have hSig: σ 1 m=∏ t∈m.primeFactors,(t+1):=(squarefree_moments154 hm he).2
  constructor
  · calc
      _=∏ t∈m.primeFactors,(((t-1:ℕ):ℚ)/(t:ℚ)) := by
        apply Finset.prod_congr rfl
        intro t ht
        have hT:=Nat.prime_of_mem_primeFactors ht
        have P:(t:ℚ)≠0 := by exact_mod_cast hT.ne_zero
        rw [Nat.cast_sub hT.one_lt.le,Nat.cast_one]
        unfold inv193
        field_simp
      _=_ := by rw [Finset.prod_div_distrib,←Nat.cast_prod,←Nat.cast_prod,←hPhi,hProd]
  · calc
      _=∏ t∈m.primeFactors,(((t+1:ℕ):ℚ)/(t:ℚ)) := by
        apply Finset.prod_congr rfl
        intro t ht
        have hT:=Nat.prime_of_mem_primeFactors ht
        have P:(t:ℚ)≠0 := by exact_mod_cast hT.ne_zero
        push_cast
        unfold inv193
        field_simp
      _=_ := by rw [Finset.prod_div_distrib,←Nat.cast_prod,←Nat.cast_prod,←hSig,hProd]

private theorem normalized_square193 {m:ℕ}(hm:m≠0)
    (he:∀ t∈m.primeFactors,m.factorization t=1):
    (∏ t∈m.primeFactors,(1-(inv193 t)^2))=
      ((m.totient:ℚ)*((σ 1 m:ℕ):ℚ))/(m:ℚ)^2 := by
  obtain ⟨hF,hG⟩:=normalized_products193 hm he
  have E:(∏ t∈m.primeFactors,(1-(inv193 t)^2))=
      (∏ t∈m.primeFactors,(1-inv193 t))*(∏ t∈m.primeFactors,(1+inv193 t)) := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro t ht
    ring
  rw [E,hF,hG]
  ring

/-- The product lower bound controls the entire cofactor reciprocal
tail, with no bound on the number of prime factors. -/
theorem cofactor_tail193 {r m:ℕ}(hr:4096 ≤ r)(hm:m≠0)
    (he:∀ t∈m.primeFactors,m.factorization t=1)
    (hLarge:r^3*(m.totient*σ 1 m)+2*m^2 ≥ r^3*m^2) :
    r^3*(m-m.totient)^2 ≤ 3*m.primeFactors.card*m^2 := by
  let S:=m.primeFactors
  let F:=∏ t∈S,(1-inv193 t)
  let P:=∏ t∈S,(1-(inv193 t)^2)
  let Q:=∑ t∈S,inv193 t
  let Z:=∑ t∈S,(inv193 t)^2
  let R:ℚ:=(r:ℚ)^3
  let M:ℚ:=(m:ℚ)
  let k:ℚ:=(S.card:ℚ)
  obtain ⟨hF0,hQ0,hFQ,_⟩:=prod_loss193 S inv193 (fun t ht=>inv_bounds193 (Nat.prime_of_mem_primeFactors ht))
  obtain ⟨hP0,hZ0,_,hPZ⟩:=prod_loss193 S (fun t=>inv193 t^2) (fun t ht=>by
    obtain ⟨h0,h1⟩:=inv_bounds193 (Nat.prime_of_mem_primeFactors ht)
    refine ⟨sq_nonneg _,?_⟩
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)])
  change 0 ≤ F at hF0
  change 0 ≤ Q at hQ0
  change 1-F ≤ Q at hFQ
  change 0 ≤ P at hP0
  change 0 ≤ Z at hZ0
  change P*(1+Z) ≤ 1 at hPZ
  have hF : F=(m.totient:ℚ)/M := (normalized_products193 hm he).1
  have hP : P=(m.totient:ℚ)*((σ 1 m:ℕ):ℚ)/M^2 := normalized_square193 hm he
  have hM:0 < M:=by dsimp[M];exact_mod_cast Nat.pos_of_ne_zero hm
  have hR6:6 ≤ R:=by
    dsimp[R]
    have H:=Nat.pow_le_pow_left (show 2 ≤ r by omega) 3
    norm_num at H
    exact_mod_cast (show 6 ≤ r^3 by omega)
  have hR:0 < R:=by linarith
  have hK:0 ≤ k:=by dsimp[k];positivity
  have hPL:R ≤ R*P+2 := by
    rw [hP]
    have H : (r:ℚ)^3*((m.totient:ℚ)*((σ 1 m:ℕ):ℚ))+2*(m:ℚ)^2 ≥ (r:ℚ)^3*(m:ℚ)^2 := by exact_mod_cast hLarge
    dsimp [R,M] at *
    have hN:0 < (m:ℚ)^2:=by positivity
    have E : (r:ℚ)^3*((m.totient:ℚ)*((σ 1 m:ℕ):ℚ))/(m:ℚ)^2+2 =
        ((r:ℚ)^3*((m.totient:ℚ)*((σ 1 m:ℕ):ℚ))+2*(m:ℚ)^2)/(m:ℚ)^2 := by field_simp
    rw [←mul_div_assoc,E]
    exact (le_div_iff₀ hN).mpr H
  have HP:=mul_le_mul_of_nonneg_right hPL (show 0 ≤ 1+Z by linarith)
  have HQ:=mul_le_mul_of_nonneg_left hPZ hR.le
  have HZ : (R-2)*Z ≤ 2 := by nlinarith only[HP,HQ]
  have HZ1:Z ≤ 1/2 := by
    have D:=mul_nonneg (show 0 ≤ R-6 by linarith) hZ0
    nlinarith only[HZ,D]
  have HZ2:R*Z ≤ 3 := by nlinarith only[HZ,HZ1]
  have hC:Q^2 ≤ k*Z := by
    dsimp [Q,k,Z]
    exact sq_sum_le_card_mul_sum_sq (s:=S) (f:=inv193)
  have hT:(m.totient:ℚ) ≤ M:=by dsimp[M];exact_mod_cast Nat.totient_le m
  have hX:0 ≤ 1-F:=by rw[hF];have H: (m.totient:ℚ)/M ≤ 1:=(div_le_iff₀ hM).mpr (by simpa using hT);linarith
  have hSQ:(1-F)^2 ≤ Q^2 := by
    nlinarith only[mul_nonneg (sub_nonneg.mpr hFQ) (add_nonneg hX hQ0)]
  have U:=mul_le_mul_of_nonneg_left (hSQ.trans hC) hR.le
  have V:=mul_le_mul_of_nonneg_left HZ2 hK
  have Y:R*(1-F)^2 ≤ 3*k:=by nlinarith only[U,V]
  rw[hF] at Y
  have E:(1-(m.totient:ℚ)/M)^2=((m:ℚ)-(m.totient:ℚ))^2/M^2 := by
    dsimp[M]
    field_simp
  rw[E] at Y
  have J : R*((m:ℚ)-(m.totient:ℚ))^2 ≤ 3*k*M^2 := by
    have hN:0 < M^2:=by positivity
    exact (div_le_iff₀ hN).mp (by simpa [mul_div_assoc] using Y)
  dsimp [R,k,M,S] at J
  rw [←Nat.cast_sub (Nat.totient_le m)] at J
  exact_mod_cast J
/-- The upper cubic carrier bounds the normalized product deficit of
the entire squarefree cofactor by 2/r³. -/
theorem cofactor_product_lower193 {u r p q m B:ℕ}
    (hR:4096 ≤ r)(hp:p.Prime)(hq:q.Prime)(hrp:r < p)(hpq:p < q)
    (hm:m≠0)(hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m)
    (hBM:B*(p*q)=carrier152 r)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hSig:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    r^3*(m.totient*σ 1 m)+2*m^2 ≥ r^3*m^2 := by
  have hrPos:0 < r:=by omega
  have hpPos:=hp.pos
  let G:=4*(r^3+2*r^2+3*r+3)
  let F:=carrier152 r
  let C:=sigmaCarrier154 r
  have D:=defect_identity192 (show 1 ≤ r by omega) hp hq hpq.ne hcp hcq hU hBM hPhi hSig
  change r^3*(u.totient*σ 1 u)+u^2+G*u+F*C=r^3*u^2 at D
  have hP:r^2 < p^2 := Nat.pow_lt_pow_left hrp (by decide:2≠0)
  have hQ:r^2 < q^2 := Nat.pow_lt_pow_left (hrp.trans hpq) (by decide:2≠0)
  have hPQ:r^4 < p^2*q^2 := by
    have H:=Nat.mul_lt_mul_of_pos_right hP (show 0 < r^2 by positivity)
    have I:=Nat.mul_lt_mul_of_pos_left hQ (show 0 < p^2 by positivity)
    nlinarith only[H,I]
  have hUlow:r^4 < u := by
    rw [hU]
    exact hPQ.trans_le (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm))
  have hPos:0 < u:=by omega
  have hF:F < r^3 := (carrier_bound158 hR).2
  have hC:C < 2*r^4 := (sigmaCarrier_bound156 hR).2
  have hCP:0 < C := (sigmaCarrier_bound156 hR).1
  have h1:=Nat.mul_le_mul_right r hR
  have h2:=Nat.mul_le_mul_right (r^2) hR
  have hG:G < 8*r^3 := by dsimp [G];nlinarith only[h1,h2,hR]
  have hG2:=Nat.mul_le_mul_right (r^3) (show 16 ≤ r by omega)
  have hGbound:2*G < u := by nlinarith only[hG,hG2,hUlow]
  have hGmul:=Nat.mul_lt_mul_of_pos_right hGbound hPos
  have hFC:F*C < 2*r^7 := by
    have H:=Nat.mul_lt_mul_of_pos_right hF hCP
    have I:=Nat.mul_lt_mul_of_pos_left hC (show 0 < r^3 by positivity)
    nlinarith only[H,I]
  have K:=Nat.mul_le_mul_right (r^7) (show 4 ≤ r by omega)
  have K3:=Nat.mul_lt_mul_of_pos_right hUlow (show 0 < r^4 by positivity)
  have K4:=Nat.mul_lt_mul_of_pos_left hUlow hPos
  have hE:G*u+F*C < u^2 := by nlinarith only[hGmul,hFC,K,K3,K4]
  have hTot:r^3*u^2 ≤ r^3*(u.totient*σ 1 u)+2*u^2 := by nlinarith only[D,hE]
  have hCo : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have P:u.totient=(p*q)*((p-1)*(q-1)*m.totient) := by
    rw [hU,Nat.totient_mul (Nat.Coprime.mul_left (hcp.pow_left 2) (hcq.pow_left 2)),
      Nat.totient_mul ((hCo.pow_left 2).pow_right 2),Nat.totient_prime_pow hp (by decide:0 < 2),
      Nat.totient_prime_pow hq (by decide:0 < 2)]
    ring
  have Z:=sigma_lower190 hp hq hpq.ne hcp hcq hU
  have E:u.totient*σ 1 u=
      (p*(p-1)*(p^2+p+1))*(q*(q-1)*(q^2+q+1))*(m.totient*σ 1 m) := by
    rw [P,Z];ring
  have L:=Nat.mul_le_mul (squared_prime_loss192 hp) (squared_prime_loss192 hq)
  have L1:=Nat.mul_le_mul_right (m.totient*σ 1 m) L
  rw [←E] at L1
  have L2:=Nat.mul_le_mul_left (r^3) L1
  have hUsq:u^2=p^4*q^4*m^2:=by rw[hU];ring
  rw [hUsq] at hTot
  by_contra! h
  have J:=Nat.mul_lt_mul_of_pos_left h (show 0 < p^4*q^4 by have := hq.pos; positivity)
  nlinarith only[J,hTot,L2]

/-- At the required scale r ≥ 4096, the dyadic carrier restricts
the cofactor count to strictly below floor(r/80). -/
private theorem dyadic_growth193 (n:ℕ):
    2*(80*(52+n))^4 < 2^(51+n) := by
  induction n with
  | zero=>norm_num
  | succ n ih =>
    have h:7*(52+n+1) ≤ 8*(52+n) := by omega
    have hpow:=Nat.pow_le_pow_left h 4
    norm_num [mul_pow] at hpow
    have hG:(52+n+1)^4 ≤ 2*(52+n)^4 := by omega
    have I:=Nat.mul_le_mul_left (2*(80:ℕ)^4) hG
    have J:=Nat.mul_lt_mul_of_pos_left ih (by decide:0 < (2:ℕ))
    have E:51+(n+1)=(51+n)+1 := by omega
    rw[E,pow_succ]
    change 2*(80*(52+n+1))^4 < 2^(51+n)*2
    have I1:2*(80*(52+n+1))^4 ≤ 2*(2*(80*(52+n))^4) := by
      simpa only[mul_pow,mul_assoc,mul_left_comm,mul_comm] using I
    exact I1.trans_lt (by simpa only[mul_comm] using J)

theorem support_card_eighty193 {r k:ℕ}(hr:4096 ≤ r)
    (hd:2^k∣primCarrier178 r):80*k ≤ r := by
  let q:=r/80
  have hq:51 ≤ q := by dsimp[q];omega
  have hrq:r < 80*(q+1) := by dsimp[q];omega
  have hG:=dyadic_growth193 (q-51)
  have h1:51+(q-51)=q:=by omega
  have h2:52+(q-51)=q+1:=by omega
  rw [h1,h2] at hG
  have hrp:=Nat.pow_lt_pow_left hrq (by decide:4≠0)
  have hrp2:=Nat.mul_lt_mul_of_pos_left hrp (by decide:0 < (2:ℕ))
  have hR1:=Nat.mul_le_mul_right r hr
  have hR2:=Nat.mul_le_mul_right (r^2) hr
  have hR3:=Nat.mul_le_mul_right (r^3) hr
  have hC:primCarrier178 r < 2*r^4 := by
    unfold primCarrier178
    nlinarith only[hR1,hR2,hR3,hr]
  have hCp:0 < primCarrier178 r:=by unfold primCarrier178;omega
  have hD:=Nat.le_of_dvd hCp hd
  have hK:k < q := by
    by_contra! h
    have H:=Nat.pow_le_pow_right (by decide:0 < (2:ℕ)) h
    omega
  dsimp [q] at hK
  omega

/-- If both repeated primes were at least 5r/2, the cofactor totient
loss would be at least one fifth of the entire normalized loss. -/
private theorem large_repeated_tail193 {r p q m B:ℕ}
    (hr:0 < r)(hp:p.Prime)(hq:q.Prime)(hm:m≠0)
    (hP:5*r ≤ 2*p)(hQ:5*r ≤ 2*q)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B):
    m ≤ 5*r*(m-m.totient) := by
  let W:=p*q
  let β:=beta154 r p q
  have hp1:1 ≤ p:=hp.one_lt.le
  have hq1:1 ≤ q:=hq.one_lt.le
  have hr1:1 ≤ r:=by omega
  have hp0:=hp.pos
  have hq0:=hq.pos
  have hβ:0 < β := by
    dsimp[β,beta154]
    exact Nat.mul_pos (Nat.mul_pos hr (Nat.sub_pos_of_lt hp.one_lt)) (Nat.sub_pos_of_lt hq.one_lt)
  have H1:5*r*p ≤ 2*W:=by dsimp[W];simpa [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_left p hQ
  have H2:5*r*q ≤ 2*W:=by dsimp[W];simpa [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_left q hP
  have H1r:=Nat.mul_le_mul_left r H1
  have H2r:=Nat.mul_le_mul_left r H2
  have HB:β ≤ r*W:=by
    dsimp[β,beta154,W]
    simpa only[mul_assoc] using Nat.mul_le_mul_left r (Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1))
  have D:5*r*((r-1)*W)+β ≤ 5*r*β := by
    dsimp [W,β,beta154] at *
    zify [hr1,hp1,hq1] at H1r H2r HB ⊢
    nlinarith only[H1r,H2r,HB]
  change (r-1)*W*m=β*m.totient+B at hPhi
  have J:β*m.totient ≤ (r-1)*W*m:=by omega
  have I:=Nat.mul_le_mul_right m D
  have U:=Nat.mul_le_mul_left (5*r) J
  have K:β*(5*r*m.totient+m) ≤ β*(5*r*m) := by nlinarith only[I,U]
  have L:5*r*m.totient+m ≤ 5*r*m:= (Nat.mul_le_mul_left_iff hβ).mp K
  have hM:m.totient ≤ m:=Nat.totient_le m
  have E:m.totient+(m-m.totient)=m:=Nat.add_sub_of_le hM
  have F:=congrArg (fun z:ℕ=>5*r*z) E
  nlinarith only[L,F]

theorem repeated_linear_bound193 {r p q m B:ℕ}
    (hr:4096 ≤ r)(hp:p.Prime)(hq:q.Prime)(hpq:p < q)(hm:m≠0)
    (hCount:80*m.primeFactors.card ≤ r)
    (hTail:r^3*(m-m.totient)^2 ≤ 3*m.primeFactors.card*m^2)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B):
    2*p < 5*r := by
  by_contra! H
  have hQ:5*r ≤ 2*q:=H.trans (Nat.mul_le_mul_left 2 hpq.le)
  have hJ:=large_repeated_tail193 (show 0 < r by omega) hp hq hm H hQ hPhi
  have hJsq:=Nat.pow_le_pow_left hJ 2
  have hM:=Nat.mul_le_mul_left r hJsq
  have hT:=Nat.mul_le_mul_left 25 hTail
  have hK:75*m.primeFactors.card < r := by omega
  have hS:=Nat.mul_lt_mul_of_pos_right hK (show 0 < m^2 by have := Nat.pos_of_ne_zero hm;positivity)
  nlinarith only[hM,hT,hS]

/-- A direct determinant inequality for the repeated-prime gap.
The cofactor reciprocal estimate controls the gap even when q
has no absolute upper bound. -/
theorem repeated_gap193 {r p q m B:ℕ}
    (hr:0 < r)(hp:p.Prime)(hq:q.Prime)(hm:m≠0)
    (hTail:r^3*(m-m.totient)^2 ≤ 3*m.primeFactors.card*m^2)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B):
    r^3*(p*q-r*(p+q-1))^2 ≤
      3*m.primeFactors.card*(beta154 r p q)^2 := by
  let W:=p*q
  let β:=beta154 r p q
  let A:=W-r*(p+q-1)
  have hr1:1 ≤ r:=by omega
  have hp1:=hp.one_lt.le
  have hq1:=hq.one_lt.le
  have hpq1:1 ≤ p+q:=by omega
  have E:β+r*(p+q-1)=r*W := by
    dsimp[β,W,beta154]
    zify [hp1,hq1,hpq1]
    ring
  have F:(r-1)*W+W=r*W := by zify [hr1];ring
  have hA:A=β-(r-1)*W := by
    dsimp[A]
    omega
  change r^3*A^2 ≤ 3*m.primeFactors.card*β^2
  by_cases hlt:β < (r-1)*W
  · have H:A=0:=by omega
    simp[H]
  have hβ:(r-1)*W ≤ β:=by omega
  have I:(r-1)*W+A=β:=by omega
  have I1:=congrArg (fun x:ℕ=>x*m) I
  change (r-1)*W*m=β*m.totient+B at hPhi
  have hM:=Nat.totient_le m
  have J:m.totient+(m-m.totient)=m:=Nat.add_sub_of_le hM
  have J1:=congrArg (fun x:ℕ=>β*x) J
  have hAM:A*m ≤ β*(m-m.totient) := by
    nlinarith only[I1,J1,hPhi,Nat.zero_le B]
  have P:=Nat.pow_le_pow_left hAM 2
  have Q:=Nat.mul_le_mul_left (r^3) P
  have R:=Nat.mul_le_mul_left (β^2) hTail
  have U:(r^3*A^2)*m^2 ≤ (3*m.primeFactors.card*β^2)*m^2 := by nlinarith only[Q,R]
  exact (Nat.mul_le_mul_right_iff (show 0 < m^2 by have := Nat.pos_of_ne_zero hm;positivity)).mp U

private def TailRules193 (r p q m:ℕ):Prop :=
  r^3*(m-m.totient)^2 ≤ 3*m.primeFactors.card*m^2 ∧
  80*m.primeFactors.card ≤ r ∧ 2*p < 5*r ∧
  r^3*(p*q-r*(p+q-1))^2 ≤ 3*m.primeFactors.card*(beta154 r p q)^2

theorem tail_rules193 {u r p q m B:ℕ}
    (hR:4096 ≤ r)(hp:p.Prime)(hq:q.Prime)(hrp:r < p)(hpq:p < q)
    (hm:m≠0)(hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m)
    (he:∀ t∈m.primeFactors,m.factorization t=1)
    (hBM:B*(p*q)=carrier152 r)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hSig:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r)
    (hDy:2^m.primeFactors.card∣primCarrier178 r):
    TailRules193 r p q m := by
  have hProd:=cofactor_product_lower193 hR hp hq hrp hpq hm hcp hcq hU hBM hPhi hSig
  have hTail:=cofactor_tail193 hR hm he hProd
  have hCount:=support_card_eighty193 hR hDy
  exact ⟨hTail,hCount,repeated_linear_bound193 hR hp hq hpq hm hCount hTail hPhi,
    repeated_gap193 (show 0 < r by omega) hp hq hm hTail hPhi⟩
/-- Exact Cauchy estimate for the cototient (compare sf_moments in
@eruannaarte #400643). Here the induction uses normalized factors. -/
private theorem exact_loss193 (S:Finset ℕ)(f:ℕ→ℚ)
    (h:∀ t∈S,0 ≤ f t ∧ f t ≤ 1) :
    (1-(∏ t∈S,(1-f t)))^2 ≤ (S.card:ℚ)*(1-(∏ t∈S,(1-f t^2))) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S ht ih =>
    have hS:∀ v∈S,0 ≤ f v ∧ f v ≤ 1 := fun v hv=>h v (Finset.mem_insert_of_mem hv)
    obtain ⟨hx0,hx1⟩:=h t (Finset.mem_insert_self _ _)
    let x:=f t
    let y:ℚ:=1-(∏ v∈S,(1-f v))
    let d:ℚ:=1-(∏ v∈S,(1-f v^2))
    let k:ℚ:=(S.card:ℚ)
    change 0 ≤ x at hx0
    change x ≤ 1 at hx1
    have H:=ih hS
    change y^2 ≤ k*d at H
    have hk:0 ≤ k:=by dsimp[k];positivity
    have hD:0 ≤ d := by
      obtain ⟨hP,hZ,_,hU⟩:=prod_loss193 S (fun v=>f v^2) (fun v hv=>by
        obtain ⟨h0,h1⟩:=hS v hv
        exact ⟨sq_nonneg _,by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]⟩)
      change 0 ≤ (∏ v∈S,(1-f v^2)) at hP
      have U:=mul_nonneg hP hZ
      dsimp[d]
      nlinarith only[hU,U]
    rw [Finset.prod_insert ht,Finset.prod_insert ht,Finset.card_insert_of_notMem ht,Nat.cast_add,Nat.cast_one]
    have hF:(∏ v∈S,(1-f v))=1-y:=by dsimp[y];ring
    have hP:(∏ v∈S,(1-f v^2))=1-d:=by dsimp[d];ring
    rw[hF,hP]
    change (1-(1-x)*(1-y))^2 ≤ (k+1)*(1-(1-x^2)*(1-d))
    have E1:1-(1-x)*(1-y)=x+(1-x)*y := by ring
    have E2:1-(1-x^2)*(1-d)=x^2+(1-x^2)*d := by ring
    rw[E1,E2]
    have hX:(1-x)^2 ≤ 1-x^2 := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
    have hXD:=mul_le_mul_of_nonneg_right hX hD
    have hMon:(k+1)*(x^2+(1-x)^2*d) ≤ (k+1)*(x^2+(1-x^2)*d) := by
      exact mul_le_mul_of_nonneg_left (add_le_add_right hXD (x^2)) (show 0 ≤ k+1 by linarith)
    apply le_trans _ hMon
    rcases eq_or_lt_of_le hk with h0|hpos
    · have hK:k=0:=h0.symm
      rw[hK,zero_mul] at H
      have hy:y=0:=by nlinarith
      simp only [hK,hy,mul_zero,add_zero,zero_add,one_mul]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hD)
    · apply (le_of_mul_le_mul_left · hpos)
      have I:=mul_nonneg (mul_nonneg (show 0 ≤ k+1 by linarith) (sq_nonneg (1-x))) (sub_nonneg.mpr H)
      have J:=sq_nonneg (k*x-(1-x)*y)
      nlinarith only[I,J]

theorem exact_cototient193 {m:ℕ}(hm:m≠0)
    (he:∀ t∈m.primeFactors,m.factorization t=1):
    (m-m.totient)^2+m.primeFactors.card*(m.totient*σ 1 m) ≤ m.primeFactors.card*m^2 := by
  have H:=exact_loss193 m.primeFactors inv193
    (fun t ht=>inv_bounds193 (Nat.prime_of_mem_primeFactors ht))
  rw [(normalized_products193 hm he).1,normalized_square193 hm he] at H
  have hM:0 < (m:ℚ):=by exact_mod_cast Nat.pos_of_ne_zero hm
  have hM2:0 < (m:ℚ)^2:=by positivity
  have hN:(m:ℚ)≠0:=hM.ne'
  have E:(1-(m.totient:ℚ)/(m:ℚ))^2=((m:ℚ)-(m.totient:ℚ))^2/(m:ℚ)^2 := by
    field_simp
  have F:(m.primeFactors.card:ℚ)*(1-(m.totient:ℚ)*((σ 1 m:ℕ):ℚ)/(m:ℚ)^2)=
      ((m.primeFactors.card:ℚ)*(m:ℚ)^2-(m.primeFactors.card:ℚ)*((m.totient:ℚ)*((σ 1 m:ℕ):ℚ)))/(m:ℚ)^2 := by
    field_simp
  rw[E,F] at H
  have I:=(div_le_div_iff_of_pos_right hM2).mp H
  have J:((m:ℚ)-(m.totient:ℚ))^2+(m.primeFactors.card:ℚ)*((m.totient:ℚ)*((σ 1 m:ℕ):ℚ)) ≤ (m.primeFactors.card:ℚ)*(m:ℚ)^2 := by linarith only[I]
  rw[←Nat.cast_sub (Nat.totient_le m)] at J
  exact_mod_cast J

private theorem carrier_ten193 {r p q B:ℕ}
    (hr:4096 ≤ r)(hp:p.Prime)(hq:q.Prime)(hrp:r < p)(hpq:p < q)
    (hr4:r%4=3)(hr3:r%3=2)(hp3:p%3=2)(hq3:q%3=2)
    (hBM:B*(p*q)=carrier152 r):10 ≤ B := by
  have hr32:(r-1)%3=1:=by omega
  have hr42:(r-1)%4=2:=by omega
  have hF3:(carrier152 r)%3=1 := by
    unfold carrier152
    norm_num [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,hr3,hr32]
  have hF4:(carrier152 r)%4=2 := by
    unfold carrier152
    norm_num [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,hr4,hr42]
  have hp2:p%2=1:=Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hq2:q%2=1:=Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hW3:(p*q)%3=1:=by norm_num[Nat.mul_mod,hp3,hq3]
  have hW2:(p*q)%2=1:=by norm_num[Nat.mul_mod,hp2,hq2]
  have E3:=congrArg (fun z:ℕ=>z%3) hBM
  rw[Nat.mul_mod,hW3,mul_one,Nat.mod_mod,hF3] at E3
  have E2:=congrArg (fun z:ℕ=>z%2) hBM
  have F2:(carrier152 r)%2=0 := by omega
  rw[Nat.mul_mod,hW2,mul_one,Nat.mod_mod,F2] at E2
  have hB4:B%4≠0:=by
    intro h
    have E:=congrArg (fun z:ℕ=>z%4) hBM
    rw[Nat.mul_mod,h,zero_mul,Nat.zero_mod,hF4] at E
    omega
  omega

private theorem cofactor_size_cubic193 {r m:ℕ}(hr:0 < r)(hm:m≠0)
    (he:∀ t∈m.primeFactors,m.factorization t=1)
    (ht:∀ t∈m.primeFactors,r^3 ≤ t^2)(hk:4 ≤ m.primeFactors.card):
    r^6 ≤ m := by
  have E:(∏ t∈m.primeFactors,t^2)=m^2 := by
    rw[Finset.prod_pow,product156 hm he]
  have H: (r^3)^m.primeFactors.card ≤ ∏ t∈m.primeFactors,t^2 :=
    Finset.pow_card_le_prod _ _ _ ht
  rw[E] at H
  have I:=Nat.pow_le_pow_right (show 0 < r^3 by positivity) hk
  by_contra! h
  have J:=Nat.pow_lt_pow_left h (by decide:2≠0)
  nlinarith only[H,I,J]

private theorem cofactor_small_error193 {r p q m B:ℕ}
    (hr:4096 ≤ r)(hB:10 ≤ B)(hBr:B < r)
    (hBM:B*(p*q)=carrier152 r)(hm:r^6 ≤ m):
    4*(r^3+2*r^2+3*r+3)*(p*q)*m+B*sigmaCarrier154 r < m^2 := by
  let G:=4*(r^3+2*r^2+3*r+3)
  let W:=p*q
  let C:=sigmaCarrier154 r
  have hrPos:0 < r := by omega
  have hmPos:0 < m := by
    have H:0 < r^6:=by positivity
    omega
  have hF:carrier152 r < r^3:=(carrier_bound158 hr).2
  have h1:=Nat.mul_le_mul_right r hr
  have h2:=Nat.mul_le_mul_right (r^2) hr
  have hG:G < 5*r^3:=by dsimp[G];nlinarith only[h1,h2,hr]
  have hB10:=Nat.mul_le_mul_right W hB
  change B*W=carrier152 r at hBM
  have hW:10*W < r^3:=by omega
  have hW1:0 < W := by
    by_contra! h
    have h0:W=0:=by omega
    rw[h0,mul_zero] at hBM
    have :=(carrier_bound158 hr).1
    omega
  have hGW1:=Nat.mul_lt_mul_of_pos_right hG hW1
  have hGW2:=Nat.mul_lt_mul_of_pos_left hW (show 0 < r^3 by positivity)
  have hGW:2*G*W < m := by nlinarith only[hGW1,hGW2,hm]
  have hGWm:=Nat.mul_lt_mul_of_pos_right hGW hmPos
  have hC:C < 2*r^4:=(sigmaCarrier_bound156 hr).2
  have hCpos:0 < C:=(sigmaCarrier_bound156 hr).1
  have hBC1:=Nat.mul_lt_mul_of_pos_right hBr hCpos
  have hBC2:=Nat.mul_lt_mul_of_pos_left hC hrPos
  have hBC:B*C < 2*r^5:=by nlinarith only[hBC1,hBC2]
  have hR:=Nat.mul_le_mul_right (r^5) (show 4 ≤ r by omega)
  have hM2:=Nat.le_mul_of_pos_right m hmPos
  change G*W*m+B*C < m^2
  nlinarith only[hGWm,hBC,hR,hM2,hm]
/-- Cancel the exact product defect through the two repeated lower
prime factors, rather than dropping their own cubic contributions. -/
theorem cubic_loss_identity193 {u r p q m B:ℕ}
    (hr:1 ≤ r)(hp:p.Prime)(hq:q.Prime)(hpq:p≠q)
    (hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m)
    (hBM:B*(p*q)=carrier152 r)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hSig:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r)
    (hD:m.totient*σ 1 m ≤ m^2):
    let X:=(p^3-1)*(q^3-1)
    let Y:=p^3+q^3-1
    let W:=p*q
    let P:=p^3*q^3
    let E:=4*(r^3+2*r^2+3*r+3)*W*m+B*sigmaCarrier154 r
    r^3*X*(m^2-m.totient*σ 1 m)+r^3*Y*m^2 = P*m^2+E := by
  dsimp only
  let X:=(p^3-1)*(q^3-1)
  let Y:=p^3+q^3-1
  let W:=p*q
  let P:=p^3*q^3
  let G:=4*(r^3+2*r^2+3*r+3)
  let C:=sigmaCarrier154 r
  let E:=G*W*m+B*C
  let A:=m.totient*σ 1 m
  have hp0:=hp.pos
  have hq0:=hq.pos
  have hW:0 < W:=by dsimp[W];positivity
  have hPQ : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hPhiU:u.totient=(p*q)*((p-1)*(q-1)*m.totient) := by
    rw [hU,Nat.totient_mul (Nat.Coprime.mul_left (hcp.pow_left 2) (hcq.pow_left 2)),
      Nat.totient_mul ((hPQ.pow_left 2).pow_right 2),Nat.totient_prime_pow hp (by decide:0 < 2),
      Nat.totient_prime_pow hq (by decide:0 < 2)]
    ring
  have hSigU:=sigma_lower190 hp hq hpq hcp hcq hU
  have hP1:1 ≤ p^3:=by have H:=Nat.pow_le_pow_left (show 1 ≤ p by omega) 3;simpa using H
  have hQ1:1 ≤ q^3:=by have H:=Nat.pow_le_pow_left (show 1 ≤ q by omega) 3;simpa using H
  have hSum:1 ≤ p^3+q^3:=by omega
  have hP3:(p-1)*(p^2+p+1)=p^3-1:=by zify [hp.one_lt.le,hP1];ring
  have hQ3:(q-1)*(q^2+q+1)=q^3-1:=by zify [hq.one_lt.le,hQ1];ring
  have hProd:u.totient*σ 1 u=W*X*A := by
    rw[hPhiU,hSigU]
    dsimp[W,X,A]
    rw[←hP3,←hQ3]
    ring
  have hU1:u=W^2*m:=by rw[hU];dsimp[W];ring
  have hU2:u^2=W*P*m^2:=by rw[hU];dsimp[W,P];ring
  have hXY:X+Y=P:=by dsimp[X,Y,P];zify[hP1,hQ1,hSum];ring
  have D:=defect_identity192 hr hp hq hpq hcp hcq hU hBM hPhi hSig
  change r^3*(u.totient*σ 1 u)+u^2+G*u+carrier152 r*C=r^3*u^2 at D
  rw[hProd,hU2,hU1,←hBM] at D
  change r^3*(W*X*A)+W*P*m^2+G*(W^2*m)+(B*W)*C=r^3*(W*P*m^2) at D
  have K:W*(r^3*X*A+P*m^2+E)=W*(r^3*P*m^2) := by
    dsimp[E]
    nlinarith only[D]
  have L: r^3*X*A+P*m^2+E=r^3*P*m^2 := (Nat.mul_left_cancel_iff hW).mp K
  have H:m^2-A+A=m^2:=Nat.sub_add_cancel hD
  have H1:=congrArg (fun z:ℕ=>r^3*X*z) H
  have H2:=congrArg (fun z:ℕ=>r^3*z*m^2) hXY
  change r^3*X*(m^2-A)+r^3*Y*m^2=P*m^2+E
  nlinarith only[L,H1,H2]

/-- The integer error is less than one cofactor square. This gives
a cubic loss carrier that cannot be negative, and a strictly sharper
combined gap/cototient inequality than the unweighted linear bound. -/
theorem cubic_loss_bound193 {r p q m B:ℕ}
    (hr:4096 ≤ r)(hp:p.Prime)(hq:q.Prime)(hm:m≠0)(hk:4 ≤ m.primeFactors.card)
    (hCau:(m-m.totient)^2+m.primeFactors.card*(m.totient*σ 1 m) ≤ m.primeFactors.card*m^2)
    (hE:4*(r^3+2*r^2+3*r+3)*(p*q)*m+B*sigmaCarrier154 r < m^2)
    (hId:r^3*((p^3-1)*(q^3-1))*(m^2-m.totient*σ 1 m)+r^3*(p^3+q^3-1)*m^2 =
      (p^3*q^3)*m^2+4*(r^3+2*r^2+3*r+3)*(p*q)*m+B*sigmaCarrier154 r):
    let X:=(p^3-1)*(q^3-1)
    let Y:=p^3+q^3-1
    let P:=p^3*q^3
    r^3*Y ≤ P ∧
    r^3*X*(m-m.totient)^2 < m.primeFactors.card*(P-r^3*Y+1)*m^2 ∧
    r^3*(m-m.totient)^2 < m.primeFactors.card*m^2 := by
  dsimp only
  let X:=(p^3-1)*(q^3-1)
  let Y:=p^3+q^3-1
  let P:=p^3*q^3
  let A:=m.totient*σ 1 m
  let k:=m.primeFactors.card
  let E:=4*(r^3+2*r^2+3*r+3)*(p*q)*m+B*sigmaCarrier154 r
  have hp1:1 ≤ p^3:=by have H:=Nat.pow_le_pow_left (show 1 ≤ p by have := hp.pos;omega) 3;simpa using H
  have hq1:1 ≤ q^3:=by have H:=Nat.pow_le_pow_left (show 1 ≤ q by have := hq.pos;omega) 3;simpa using H
  have hp2:1 < p^3:=by
    have H:=Nat.pow_lt_pow_left (show 1 < p from hp.one_lt) (by decide:3≠0)
    simpa using H
  have hq2:1 < q^3:=by
    have H:=Nat.pow_lt_pow_left (show 1 < q from hq.one_lt) (by decide:3≠0)
    simpa using H
  have hSum:1 ≤ p^3+q^3:=by omega
  have hXY:X+Y=P:=by dsimp[X,Y,P];zify[hp1,hq1,hSum];ring
  have hX:0 < X:=by dsimp[X];exact Nat.mul_pos (Nat.sub_pos_of_lt hp2) (Nat.sub_pos_of_lt hq2)
  have hY:0 < Y:=by dsimp[Y];omega
  have hM:0 < m^2:=by have := Nat.pos_of_ne_zero hm;positivity
  have hK:0 < k:=by dsimp[k];omega
  rw [add_assoc (p^3*q^3*m^2) (4*(r^3+2*r^2+3*r+3)*(p*q)*m) (B*sigmaCarrier154 r)] at hId
  change r^3*X*(m^2-A)+r^3*Y*m^2=P*m^2+E at hId
  change E < m^2 at hE
  change (m-m.totient)^2+k*A ≤ k*m^2 at hCau
  have hD:A ≤ m^2:=by
    by_contra! h
    have J:=Nat.mul_lt_mul_of_pos_left h hK
    omega
  have hYbound:r^3*Y ≤ P:=by
    by_contra! h
    have J:=Nat.mul_le_mul_right (m^2) (show P+1 ≤ r^3*Y by omega)
    nlinarith only[hId,J,hE,Nat.zero_le (r^3*X*(m^2-A))]
  let D:=P-r^3*Y
  have I:r^3*Y+D=P:=Nat.add_sub_of_le hYbound
  have I1:=congrArg (fun z:ℕ=>z*m^2) I
  have Z:r^3*X*(m^2-A)=D*m^2+E:=by nlinarith only[hId,I1]
  have hA:m^2-A+A=m^2:=Nat.sub_add_cancel hD
  have hA1:=congrArg (fun z:ℕ=>k*z) hA
  have L:(m-m.totient)^2 ≤ k*(m^2-A):=by nlinarith only[hCau,hA1]
  have L1:=Nat.mul_le_mul_left (r^3*X) L
  have Z1:=congrArg (fun z:ℕ=>k*z) Z
  have E1:=Nat.mul_lt_mul_of_pos_left hE hK
  have hStrict:r^3*X*(m-m.totient)^2 < k*(D+1)*m^2:=by nlinarith only[L1,Z1,E1]
  have hR:2 ≤ r^3:=by have H:=Nat.pow_le_pow_left (show 2 ≤ r by omega) 3;norm_num at H;omega
  have hRY:=Nat.mul_le_mul_right Y hR
  have hDX:D+1 ≤ X:=by omega
  have hUX:=Nat.mul_le_mul_right (m^2) (Nat.mul_le_mul_left k hDX)
  have hFinal:r^3*(m-m.totient)^2 < k*m^2:=by
    have H:r^3*X*(m-m.totient)^2 < k*X*m^2:=hStrict.trans_le hUX
    by_contra! h
    have J:=Nat.mul_le_mul_left X h
    nlinarith only[H,J]
  exact ⟨hYbound,hStrict,hFinal⟩
private theorem gap_phi_bound193 {r p q m B:ℕ}
    (hr:0 < r)(hp:p.Prime)(hq:q.Prime)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B):
    (p*q-r*(p+q-1))*m ≤ (beta154 r p q)*(m-m.totient) := by
  let W:=p*q
  let β:=beta154 r p q
  let A:=W-r*(p+q-1)
  have hr1:1 ≤ r:=by omega
  have hp1:=hp.one_lt.le
  have hq1:=hq.one_lt.le
  have hpq1:1 ≤ p+q:=by omega
  have E:β+r*(p+q-1)=r*W := by
    dsimp[β,W,beta154]
    zify [hp1,hq1,hpq1]
    ring
  have F:(r-1)*W+W=r*W := by zify [hr1];ring
  have hA:A=β-(r-1)*W := by dsimp[A];omega
  change A*m ≤ β*(m-m.totient)
  by_cases hlt:β < (r-1)*W
  · have H:A=0:=by omega
    simp[H]
  have hβ:(r-1)*W ≤ β:=by omega
  have I:(r-1)*W+A=β:=by omega
  have I1:=congrArg (fun x:ℕ=>x*m) I
  change (r-1)*W*m=β*m.totient+B at hPhi
  have hM:=Nat.totient_le m
  have J:m.totient+(m-m.totient)=m:=Nat.add_sub_of_le hM
  have J1:=congrArg (fun x:ℕ=>β*x) J
  nlinarith only[I1,J1,hPhi,Nat.zero_le B]

theorem cubic_gap_bound193 {r p q m B:ℕ}
    (hr:0 < r)(hp:p.Prime)(hq:q.Prime)(hm:m≠0)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hCubic:r^3*((p^3-1)*(q^3-1))*(m-m.totient)^2 <
        m.primeFactors.card*(p^3*q^3-r^3*(p^3+q^3-1)+1)*m^2):
    r^3*((p^3-1)*(q^3-1))*(p*q-r*(p+q-1))^2 <
      m.primeFactors.card*(p^3*q^3-r^3*(p^3+q^3-1)+1)*(beta154 r p q)^2 := by
  let β:=beta154 r p q
  let A:=p*q-r*(p+q-1)
  let X:=(p^3-1)*(q^3-1)
  let D:=p^3*q^3-r^3*(p^3+q^3-1)
  let k:=m.primeFactors.card
  have hβ:0 < β := by
    dsimp[β,beta154]
    exact Nat.mul_pos (Nat.mul_pos hr (Nat.sub_pos_of_lt hp.one_lt)) (Nat.sub_pos_of_lt hq.one_lt)
  have hg:=gap_phi_bound193 hr hp hq hPhi
  change A*m ≤ β*(m-m.totient) at hg
  change r^3*X*(m-m.totient)^2 < k*(D+1)*m^2 at hCubic
  have I:=Nat.mul_le_mul_left (r^3*X) (Nat.pow_le_pow_left hg 2)
  have J:=Nat.mul_lt_mul_of_pos_left hCubic (show 0 < β^2 by positivity)
  change r^3*X*A^2 < k*(D+1)*β^2
  by_contra! h
  have K:=Nat.mul_le_mul_right (m^2) h
  nlinarith only[I,J,K]

/-- With both repeated primes beyond sixteen sevenths of the upper
base, the cofactor totient loss is at least 1/(8r). -/
private theorem repeated_tail_eight193 {r p q m B:ℕ}
    (hr:0 < r)(hp:p.Prime)(hq:q.Prime)
    (hP:16*r ≤ 7*p)(hQ:16*r ≤ 7*q)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B):
    m ≤ 8*r*(m-m.totient) := by
  let W:=p*q
  let β:=beta154 r p q
  have hp1:1 ≤ p:=hp.one_lt.le
  have hq1:1 ≤ q:=hq.one_lt.le
  have hr1:1 ≤ r:=by omega
  have hβ:0 < β := by
    dsimp[β,beta154]
    exact Nat.mul_pos (Nat.mul_pos hr (Nat.sub_pos_of_lt hp.one_lt)) (Nat.sub_pos_of_lt hq.one_lt)
  have H1:16*r*p ≤ 7*W:=by dsimp[W];simpa [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_left p hQ
  have H2:16*r*q ≤ 7*W:=by dsimp[W];simpa [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_left q hP
  have H1r:=Nat.mul_le_mul_left r H1
  have H2r:=Nat.mul_le_mul_left r H2
  have HB:β ≤ r*W:=by
    dsimp[β,beta154,W]
    simpa only[mul_assoc] using Nat.mul_le_mul_left r (Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1))
  have D:8*r*((r-1)*W)+β ≤ 8*r*β := by
    dsimp [W,β,beta154] at *
    zify [hr1,hp1,hq1] at H1r H2r HB ⊢
    nlinarith only[H1r,H2r,HB]
  change (r-1)*W*m=β*m.totient+B at hPhi
  have J:β*m.totient ≤ (r-1)*W*m:=by omega
  have I:=Nat.mul_le_mul_right m D
  have U:=Nat.mul_le_mul_left (8*r) J
  have K:β*(8*r*m.totient+m) ≤ β*(8*r*m) := by nlinarith only[I,U]
  have L:8*r*m.totient+m ≤ 8*r*m:= (Nat.mul_le_mul_left_iff hβ).mp K
  have E:m.totient+(m-m.totient)=m:=Nat.add_sub_of_le (Nat.totient_le m)
  have F:=congrArg (fun z:ℕ=>8*r*z) E
  nlinarith only[L,F]

theorem repeated_linear_sharp193 {r p q m B:ℕ}
    (hr:4096 ≤ r)(hp:p.Prime)(hq:q.Prime)(hpq:p < q)(hm:m≠0)
    (hCount:80*m.primeFactors.card ≤ r)
    (hTail:r^3*(m-m.totient)^2 < m.primeFactors.card*m^2)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B):
    7*p < 16*r := by
  by_contra! H
  have hQ:16*r ≤ 7*q:=H.trans (Nat.mul_le_mul_left 7 hpq.le)
  have hJ:=repeated_tail_eight193 (show 0 < r by omega) hp hq H hQ hPhi
  have hJsq:=Nat.pow_le_pow_left hJ 2
  have hM:=Nat.mul_le_mul_left r hJsq
  have hT:=Nat.mul_lt_mul_of_pos_left hTail (by decide:0 < (64:ℕ))
  have hK:64*m.primeFactors.card ≤ r := by omega
  have hS:=Nat.mul_le_mul_right (m^2) hK
  nlinarith only[hM,hT,hS]

private def CubicDefectRules193 (r p q m:ℕ):Prop :=
  r^3*(p^3+q^3-1) ≤ p^3*q^3 ∧
  r^3*((p^3-1)*(q^3-1))*(m-m.totient)^2 <
    m.primeFactors.card*(p^3*q^3-r^3*(p^3+q^3-1)+1)*m^2 ∧
  r^3*(m-m.totient)^2 < m.primeFactors.card*m^2 ∧
  r^3*((p^3-1)*(q^3-1))*(p*q-r*(p+q-1))^2 <
    m.primeFactors.card*(p^3*q^3-r^3*(p^3+q^3-1)+1)*(beta154 r p q)^2 ∧
  7*p < 16*r

theorem cubic_defect_rules193 {u r p q m B:ℕ}
    (hR:4096 ≤ r)(hp:p.Prime)(hq:q.Prime)(hrp:r < p)(hpq:p < q)
    (hm:m≠0)(hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m)
    (he:∀ t∈m.primeFactors,m.factorization t=1)
    (hFour:4 ≤ m.primeFactors.card)(hSize:∀ t∈m.primeFactors,r^3 ≤ t^2)
    (hr4:r%4=3)(hr3:r%3=2)(hp3:p%3=2)(hq3:q%3=2)
    (hBr:B < r)(hBM:B*(p*q)=carrier152 r)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hSig:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r)
    (hDy:2^m.primeFactors.card∣primCarrier178 r):
    CubicDefectRules193 r p q m := by
  have hC:=exact_cototient193 hm he
  have hD:m.totient*σ 1 m ≤ m^2:=by
    by_contra! h
    have H:=Nat.mul_lt_mul_of_pos_left h (show 0 < m.primeFactors.card by omega)
    omega
  have hB:=carrier_ten193 hR hp hq hrp hpq hr4 hr3 hp3 hq3 hBM
  have hM:=cofactor_size_cubic193 (show 0 < r by omega) hm he hSize hFour
  have hE:=cofactor_small_error193 hR hB hBr hBM hM
  have hID:=cubic_loss_identity193 (show 1 ≤ r by omega) hp hq hpq.ne hcp hcq hU hBM hPhi hSig hD
  have ⟨hCubic,hTail,hSharp⟩:=cubic_loss_bound193 hR hp hq hm hFour hC hE (by simpa only[add_assoc] using hID)
  have hCount:=support_card_eighty193 hR hDy
  have hGap:=cubic_gap_bound193 (show 0 < r by omega) hp hq hm hPhi hTail
  exact ⟨hCubic,hTail,hSharp,hGap,repeated_linear_sharp193 hR hp hq hpq hm hCount hSharp hPhi⟩

/-- If the larger repeated prime lies beyond twice the linear
hyperbola, the cubic-corrected defect forces the smaller prime
to be within O(k) of the upper square base. -/
theorem far_gap_linear194 {r p q k:ℕ}
    (hR:4096 ≤ r)(hrp:r < p)(hpq:p < q)
    (hY:r^3*(p^3+q^3-1) ≤ p^3*q^3)
    (hG:r^3*((p^3-1)*(q^3-1))*(p*q-r*(p+q-1))^2 <
      k*(p^3*q^3-r^3*(p^3+q^3-1)+1)*(beta154 r p q)^2)
    (hFar:2*r*(p-1) ≤ (p-r)*q):
    r*(p-r) < 12*k*(p-1) := by
  let d:=p-r
  let A:=p*q-r*(p+q-1)
  let X:=(p^3-1)*(q^3-1)
  let Y:=p^3+q^3-1
  let P:=p^3*q^3
  let β:=beta154 r p q
  let D:=P-r^3*Y
  have hr0:0 < r:=by omega
  have hp0:0 < p:=by omega
  have hq0:0 < q:=by omega
  have hp1:1 ≤ p:=by omega
  have hq1:1 ≤ q:=by omega
  have hpq1:1 ≤ p+q:=by omega
  have hP1:1 ≤ p^3:=by simpa using Nat.pow_le_pow_left hp1 3
  have hQ1:1 ≤ q^3:=by simpa using Nat.pow_le_pow_left hq1 3
  have hS1:1 ≤ p^3+q^3:=by omega
  have hDiff:r^3 ≤ p^3:=Nat.pow_le_pow_left hrp.le 3
  have hd:0 < d:=by dsimp[d];omega
  have hEq:p=r+d:=by dsimp[d];omega
  have hY1:1 ≤ p^3-1:=by
    have H:1 < p^3:=by simpa using Nat.pow_lt_pow_left (show 1 < p by omega) (by decide:3≠0)
    omega
  have hR1:1 ≤ r^3:=by simpa using Nat.pow_le_pow_left (show 1 ≤ r by omega) 3
  have hD1:r^3*Y+D=P:=Nat.add_sub_of_le hY
  have hJ:(p^3-r^3)*q^3+r^3*Y=P+r^3*(p^3-1) := by
    dsimp[Y,P]
    zify[hDiff,hS1,hP1]
    ring
  have hJ1:=Nat.mul_le_mul hR1 hY1
  have hD2:D+1 ≤ (p^3-r^3)*q^3:=by omega
  have hPX:p^2*(p-1) ≤ p^3-1:=by zify[hp1,hP1];nlinarith
  have hQX:q^2*(q-1) ≤ q^3-1:=by zify[hq1,hQ1];nlinarith
  have hX:p^2*q^2*(p-1)*(q-1) ≤ X:=by
    have H:=Nat.mul_le_mul hPX hQX
    dsimp[X]
    nlinarith only[H]
  change r^3*X*A^2 < k*(D+1)*β^2 at hG
  have h1:=Nat.mul_le_mul_right (r^3*A^2) hX
  have h2:=Nat.mul_le_mul_right (k*β^2) hD2
  have hB:r^3*p^2*q^2*(p-1)*(q-1)*A^2 < k*(p^3-r^3)*q^3*β^2:=by
    nlinarith only[h1,h2,hG]
  let C:=r^2*q^2*(p-1)*(q-1)
  have hC:0 < C:=by
    dsimp[C]
    have hP:0 < p-1:=by omega
    have hQ:0 < q-1:=by omega
    positivity
  have hB2:C*(r*p^2*A^2) < C*(k*(p^3-r^3)*q*(p-1)*(q-1)) := by
    dsimp[C,β,beta154] at *
    nlinarith only[hB]
  have hB3:r*p^2*A^2 < k*(p^3-r^3)*q*(p-1)*(q-1):=by
    by_contra! h
    exact (not_le_of_gt hB2) (Nat.mul_le_mul_left C h)
  have hDiffEq:p^3-r^3=d*(p^2+p*r+r^2) := by
    dsimp[d]
    zify[hDiff,hrp.le]
    ring
  have hr2:r^2 ≤ p^2:=Nat.pow_le_pow_left hrp.le 2
  have hrp2:p*r ≤ p^2:=by simpa[pow_two] using Nat.mul_le_mul_left p hrp.le
  have hCubic:p^3-r^3 ≤ 3*p^2*d := by
    rw[hDiffEq]
    have H:=Nat.mul_le_mul_left d (show p^2+p*r+r^2 ≤ 3*p^2 by omega)
    nlinarith only[H]
  have hQq:q*(q-1) ≤ q^2:=by simpa[pow_two] using Nat.mul_le_mul_left q (Nat.sub_le q 1)
  have H1:=Nat.mul_le_mul hCubic hQq
  have H2:=Nat.mul_le_mul_left (k*(p-1)) H1
  have hB4:r*p^2*A^2 < p^2*(3*k*d*(p-1)*q^2) := by nlinarith only[hB3,H2]
  have hB5:r*A^2 < 3*k*d*(p-1)*q^2 := by
    by_contra! h
    have I:=Nat.mul_le_mul_left (p^2) h
    nlinarith only[hB4,I]
  have hEqA:r*(p+q-1)+d*q=p*q+r*(p-1) := by
    dsimp[d]
    zify [hp1,hpq1,hrp.le]
    ring
  change 2*r*(p-1) ≤ d*q at hFar
  have hFar1:2*(r*(p-1)) ≤ d*q:=by nlinarith only[hFar]
  have hGap:r*(p+q-1) ≤ p*q:=by omega
  have hA:r*(p+q-1)+A=p*q:=Nat.add_sub_of_le hGap
  have hA2:d*q ≤ 2*A:=by omega
  have Q1:=Nat.pow_le_pow_left hA2 2
  have Q2:=Nat.mul_le_mul_left r Q1
  have hFin:(d*q^2)*(r*d) < (d*q^2)*(12*k*(p-1)) := by nlinarith only[Q2,hB5]
  by_contra! h
  exact (not_le_of_gt hFin) (Nat.mul_le_mul_left (d*q^2) h)

theorem far_gap_card194 {r p k:ℕ}(hr:0 < r)(hrp:r < p)
    (hCount:80*k ≤ r)(hGap:r*(p-r) < 12*k*(p-1)):
    p-r < 15*k := by
  let d:=p-r
  have hEq:p=r+d:=by dsimp[d];omega
  change r*d < 12*k*(p-1) at hGap
  have hJ:=Nat.mul_le_mul_left (12*k) (Nat.sub_le p 1)
  have hK:=Nat.mul_le_mul_right d hCount
  have hE:=congrArg (fun z:ℕ=>12*k*z) hEq
  have h1:17*r*d < 240*k*r:=by nlinarith only[hGap,hJ,hK,hE]
  by_contra! h
  change 15*k ≤ d at h
  have h2:=Nat.mul_le_mul_left (17*r) h
  nlinarith only[h1,h2,Nat.zero_le (k*r)]

private def gapCarrier194 (d:ℕ):ℕ:=d^3+d^2+6*d-6

/-- Reduce the cubic carrier modulo p=r+d. This bounds p by a
polynomial in the small gap, without any dependence on q. -/
theorem gap_carrier_dvd194 {r p q B:ℕ}(hr:1 ≤ r)(hrp:r < p)
    (hBM:B*(p*q)=carrier152 r):
    p∣gapCarrier194 (p-r) := by
  let d:=p-r
  have hd:0 < d:=by dsimp[d];omega
  have hEq:p=r+d:=by dsimp[d];omega
  have hPos:6 ≤ d^3+d^2+6*d:=by nlinarith only[hd,Nat.zero_le (d^3),Nat.zero_le (d^2)]
  have hF:p∣carrier152 r:=by
    rw[←hBM]
    exact dvd_mul_of_dvd_right (dvd_mul_right p q) B
  have hFz:(p:ℤ)∣(carrier152 r:ℤ):=by exact_mod_cast hF
  have E:((carrier152 r:ℕ):ℤ)+(gapCarrier194 d:ℕ)=
      (p:ℤ)*((r:ℤ)^2-r*d+(d:ℤ)^2+d-r+6) := by
    dsimp[carrier152,gapCarrier194]
    push_cast [Nat.cast_sub hr,Nat.cast_sub hPos]
    rw[hEq]
    push_cast
    ring
  have H:(p:ℤ)∣((carrier152 r:ℕ):ℤ)+(gapCarrier194 d:ℕ):=by rw[E];exact dvd_mul_right _ _
  have J:=dvd_sub H hFz
  rw[add_sub_cancel_left] at J
  exact_mod_cast J

theorem gap_carrier_bound194 {r p k:ℕ}(hr:1 ≤ r)(hrp:r < p)(hk:4 ≤ k)
    (hGap:p-r < 15*k)(hD:p∣gapCarrier194 (p-r)):
    r < (16*k)^3 := by
  let d:=p-r
  have hd:0 < d:=by dsimp[d];omega
  have hPos:0 < gapCarrier194 d := by
    unfold gapCarrier194
    have H:1 ≤ d:=hd
    have I:1 ≤ d^3:=by simpa using Nat.pow_le_pow_left H 3
    have J:1 ≤ d^2:=by simpa using Nat.pow_le_pow_left H 2
    omega
  have hP:=Nat.le_of_dvd hPos hD
  have hG:gapCarrier194 d < (d+2)^3 := by
    unfold gapCarrier194
    have H:6 ≤ d^3+d^2+6*d:=by nlinarith only[hd,Nat.zero_le (d^3),Nat.zero_le (d^2)]
    zify[H]
    nlinarith
  have hD2:d+2 ≤ 16*k:=by dsimp[d] at *;omega
  have hPow:=Nat.pow_le_pow_left hD2 3
  exact (hrp.trans_le hP).trans (hG.trans_le hPow)

private theorem growth_cubic194 (n:ℕ):
    2*(16*(136+n))^12 < 2^(136+n) := by
  induction n with
  | zero=>norm_num
  | succ n ih =>
    have h:128*(136+n+1) ≤ 129*(136+n) := by omega
    have hpow:=Nat.pow_le_pow_left h 12
    norm_num [mul_pow] at hpow
    have hG:(136+n+1)^12 ≤ 2*(136+n)^12 := by omega
    have I:=Nat.mul_le_mul_left (2*(16:ℕ)^12) hG
    have J:=Nat.mul_lt_mul_of_pos_left ih (by decide:0 < (2:ℕ))
    have E:136+(n+1)=(136+n)+1 := by omega
    rw[E,pow_succ]
    change 2*(16*(136+n+1))^12 < 2^(136+n)*2
    have I1:2*(16*(136+n+1))^12 ≤ 2*(2*(16*(136+n))^12) := by
      simpa only[mul_pow,mul_assoc,mul_left_comm,mul_comm] using I
    exact I1.trans_lt (by simpa only[mul_comm] using J)

theorem far_count_cap194 {r k:ℕ}(hr:4096 ≤ r)
    (hR:r < (16*k)^3)(hDy:2^k∣primCarrier178 r):
    k < 136 := by
  have hR1:=Nat.mul_le_mul_right r hr
  have hR2:=Nat.mul_le_mul_right (r^2) hr
  have hR3:=Nat.mul_le_mul_right (r^3) hr
  have hC:primCarrier178 r < 2*r^4 := by
    unfold primCarrier178
    nlinarith only[hR1,hR2,hR3,hr]
  have hCp:0 < primCarrier178 r:=by unfold primCarrier178;omega
  have hD:=Nat.le_of_dvd hCp hDy
  have hPow:=Nat.pow_lt_pow_left hR (by decide:4≠0)
  rw[←pow_mul] at hPow
  change r^4 < (16*k)^12 at hPow
  have hPow1:=Nat.mul_lt_mul_of_pos_left hPow (by decide:0 < (2:ℕ))
  by_contra! h
  have H:=growth_cubic194 (k-136)
  rw[show 136+(k-136)=k by omega] at H
  nlinarith only[hD,hC,hPow1,H]

/-- All large-q cases give a small finite gap. -/
theorem far_gap_finite194 {r p q k B:ℕ}
    (hR:4096 ≤ r)(hrp:r < p)(hpq:p < q)(hk:4 ≤ k)
    (hY:r^3*(p^3+q^3-1) ≤ p^3*q^3)
    (hG:r^3*((p^3-1)*(q^3-1))*(p*q-r*(p+q-1))^2 <
      k*(p^3*q^3-r^3*(p^3+q^3-1)+1)*(beta154 r p q)^2)
    (hCount:80*k ≤ r)(hDy:2^k∣primCarrier178 r)
    (hBM:B*(p*q)=carrier152 r)
    (hFar:2*r*(p-1) ≤ (p-r)*q):
    k < 136 ∧ p-r < 15*k ∧ p-r < 2040 ∧ p∣gapCarrier194 (p-r) := by
  have hG1:=far_gap_linear194 hR hrp hpq hY hG hFar
  have hG2:=far_gap_card194 (show 0 < r by omega) hrp hCount hG1
  have hD:=gap_carrier_dvd194 (show 1 ≤ r by omega) hrp hBM
  have hR1:=gap_carrier_bound194 (show 1 ≤ r by omega) hrp hk hG2 hD
  have hK:=far_count_cap194 hR hR1 hDy
  exact ⟨hK,hG2,by omega,hD⟩


theorem gap_slope196 {r p q k:ℕ}
    (hR:4096 ≤ r)(hrp:r < p)(hpq:p < q)
    (hY:r^3*(p^3+q^3-1) ≤ p^3*q^3)
    (hG:r^3*((p^3-1)*(q^3-1))*(p*q-r*(p+q-1))^2 <
      k*(p^3*q^3-r^3*(p^3+q^3-1)+1)*(beta154 r p q)^2)
    :r*(p*q-r*(p+q-1))^2 < 3*k*(p-r)*(p-1)*q^2 := by
  let d:=p-r
  let A:=p*q-r*(p+q-1)
  let X:=(p^3-1)*(q^3-1)
  let Y:=p^3+q^3-1
  let P:=p^3*q^3
  let β:=beta154 r p q
  let D:=P-r^3*Y
  have hr0:0 < r:=by omega
  have hp0:0 < p:=by omega
  have hq0:0 < q:=by omega
  have hp1:1 ≤ p:=by omega
  have hq1:1 ≤ q:=by omega
  have hpq1:1 ≤ p+q:=by omega
  have hP1:1 ≤ p^3:=by simpa using Nat.pow_le_pow_left hp1 3
  have hQ1:1 ≤ q^3:=by simpa using Nat.pow_le_pow_left hq1 3
  have hS1:1 ≤ p^3+q^3:=by omega
  have hDiff:r^3 ≤ p^3:=Nat.pow_le_pow_left hrp.le 3
  have hd:0 < d:=by dsimp[d];omega
  have hEq:p=r+d:=by dsimp[d];omega
  have hY1:1 ≤ p^3-1:=by
    have H:1 < p^3:=by simpa using Nat.pow_lt_pow_left (show 1 < p by omega) (by decide:3≠0)
    omega
  have hR1:1 ≤ r^3:=by simpa using Nat.pow_le_pow_left (show 1 ≤ r by omega) 3
  have hD1:r^3*Y+D=P:=Nat.add_sub_of_le hY
  have hJ:(p^3-r^3)*q^3+r^3*Y=P+r^3*(p^3-1) := by
    dsimp[Y,P]
    zify[hDiff,hS1,hP1]
    ring
  have hJ1:=Nat.mul_le_mul hR1 hY1
  have hD2:D+1 ≤ (p^3-r^3)*q^3:=by omega
  have hPX:p^2*(p-1) ≤ p^3-1:=by zify[hp1,hP1];nlinarith
  have hQX:q^2*(q-1) ≤ q^3-1:=by zify[hq1,hQ1];nlinarith
  have hX:p^2*q^2*(p-1)*(q-1) ≤ X:=by
    have H:=Nat.mul_le_mul hPX hQX
    dsimp[X]
    nlinarith only[H]
  change r^3*X*A^2 < k*(D+1)*β^2 at hG
  have h1:=Nat.mul_le_mul_right (r^3*A^2) hX
  have h2:=Nat.mul_le_mul_right (k*β^2) hD2
  have hB:r^3*p^2*q^2*(p-1)*(q-1)*A^2 < k*(p^3-r^3)*q^3*β^2:=by
    nlinarith only[h1,h2,hG]
  let C:=r^2*q^2*(p-1)*(q-1)
  have hC:0 < C:=by
    dsimp[C]
    have hP:0 < p-1:=by omega
    have hQ:0 < q-1:=by omega
    positivity
  have hB2:C*(r*p^2*A^2) < C*(k*(p^3-r^3)*q*(p-1)*(q-1)) := by
    dsimp[C,β,beta154] at *
    nlinarith only[hB]
  have hB3:r*p^2*A^2 < k*(p^3-r^3)*q*(p-1)*(q-1):=by
    by_contra! h
    exact (not_le_of_gt hB2) (Nat.mul_le_mul_left C h)
  have hDiffEq:p^3-r^3=d*(p^2+p*r+r^2) := by
    dsimp[d]
    zify[hDiff,hrp.le]
    ring
  have hr2:r^2 ≤ p^2:=Nat.pow_le_pow_left hrp.le 2
  have hrp2:p*r ≤ p^2:=by simpa[pow_two] using Nat.mul_le_mul_left p hrp.le
  have hCubic:p^3-r^3 ≤ 3*p^2*d := by
    rw[hDiffEq]
    have H:=Nat.mul_le_mul_left d (show p^2+p*r+r^2 ≤ 3*p^2 by omega)
    nlinarith only[H]
  have hQq:q*(q-1) ≤ q^2:=by simpa[pow_two] using Nat.mul_le_mul_left q (Nat.sub_le q 1)
  have H1:=Nat.mul_le_mul hCubic hQq
  have H2:=Nat.mul_le_mul_left (k*(p-1)) H1
  have hB4:r*p^2*A^2 < p^2*(3*k*d*(p-1)*q^2) := by nlinarith only[hB3,H2]
  have hB5:r*A^2 < 3*k*d*(p-1)*q^2 := by
    by_contra! h
    have I:=Nat.mul_le_mul_left (p^2) h
    nlinarith only[hB4,I]
  exact hB5

/-- The gap bound and improved cofactor cardinality imply a strict
four-thirds window around the linear hyperbola. -/
theorem thin_window196 {r p q k:ℕ}(hr:0 < r)(hrp:r < p)(hpq:p < q)
    (hK:4 ≤ k)(hD:60*k ≤ p-r)(hR:340*k ≤ r)
    (hLow:r*(p+q-1) < p*q)
    (hS:r*(p*q-r*(p+q-1))^2 < 3*k*(p-r)*(p-1)*q^2):
    r*(p-1) < (p-r)*q ∧
    17*(p*q-r*(p+q-1))^2 < ((p-r)*q)^2 ∧
    3*(p-r)*q < 4*r*(p-1) ∧
    45*k*q < r*(r-1)+60*k*r := by
  let d:=p-r
  let A:=p*q-r*(p+q-1)
  have he:p=r+d:=by dsimp[d];omega
  have hd:0 < d:=by dsimp[d];omega
  have hD1:60*k ≤ d:=hD
  have hJ:=Nat.mul_le_mul_right r hD1
  have hJ1:=Nat.mul_le_mul_left 17 hJ
  have hT:=Nat.mul_le_mul_right d hR
  have hT1:=Nat.mul_le_mul_left 3 hT
  have hC:51*k*(p-1) ≤ r*d:=by
    zify[show 1 ≤ p by omega] at hJ1 hT1 ⊢
    rw[he]
    push_cast
    nlinarith only[hJ1,hT1,Nat.zero_le k]
  have hC1:=Nat.mul_le_mul_right (d*q^2) hC
  change r*A^2 < 3*k*d*(p-1)*q^2 at hS
  have hS1:=Nat.mul_lt_mul_of_pos_left hS (by decide:0 < (17:ℕ))
  have hV:r*(17*A^2) < r*((d*q)^2):=by nlinarith only[hC1,hS1]
  have hV2:=Nat.lt_of_mul_lt_mul_left hV
  have hEq:r*(p+q-1)+d*q=p*q+r*(p-1):=by
    dsimp[d]
    zify [show 1 ≤ p by omega,show 1 ≤ p+q by omega,hrp.le]
    ring
  have hEqA:r*(p+q-1)+A=p*q:=Nat.add_sub_of_le hLow.le
  have hLow2:r*(p-1) < d*q:=by omega
  have hA2:A+r*(p-1)=d*q:=by omega
  have h4A:4*A < d*q := by
    by_contra! h
    have H:=Nat.pow_le_pow_left h 2
    nlinarith only[H,hV2,Nat.zero_le (A^2)]
  have h3:3*d*q < 4*r*(p-1):=by nlinarith only[h4A,hA2]
  refine ⟨hLow2,hV2,h3,?_⟩
  have hr1:1 ≤ r:=by omega
  have hP:4*r*(p-1)=4*r*(r-1)+4*r*d:=by
    zify[show 1 ≤ p by omega,hr1]
    rw[he]
    push_cast
    ring
  by_cases H:3*q ≤ 4*r
  · have H1:=Nat.mul_le_mul_left (15*k) H
    have H0:0 < r*(r-1):=Nat.mul_pos hr (by omega)
    nlinarith only[H1,H0]
  · have H1:4*r < 3*q:=by omega
    have T:=Nat.mul_le_mul_right (3*q-4*r) hD1
    have U:d*(3*q-4*r)+4*r*d=3*d*q:=by
      zify[H1.le]
      ring
    zify[H1.le,hr1] at T U hP h3 ⊢
    nlinarith only[T,U,hP,h3]

theorem thin_window198 {r p q k:ℕ}(hr:0 < r)(hrp:r < p)(hpq:p < q)
    (hK:4 ≤ k)(hD:120*k ≤ p-r)(hR:340*k ≤ r)
    (hLow:r*(p+q-1) < p*q)
    (hS:r*(p*q-r*(p+q-1))^2 < 3*k*(p-r)*(p-1)*q^2):
    25*(p*q-r*(p+q-1))^2 < ((p-r)*q)^2 ∧
    4*(p-r)*q < 5*r*(p-1) := by
  let d:=p-r
  let A:=p*q-r*(p+q-1)
  have he:p=r+d:=by dsimp[d];omega
  have hd:0 < d:=by dsimp[d];omega
  have hD1:120*k ≤ d:=hD
  have hJ:=Nat.mul_le_mul_right r hD1
  have hJ1:=Nat.mul_le_mul_left 25 hJ
  have hT:=Nat.mul_le_mul_right d hR
  have hT1:=Nat.mul_le_mul_left 3 hT
  have hC:75*k*(p-1) ≤ r*d:=by
    zify[show 1 ≤ p by omega] at hJ1 hT1 ⊢
    rw[he]
    push_cast
    nlinarith only[hJ1,hT1,Nat.zero_le k]
  have hC1:=Nat.mul_le_mul_right (d*q^2) hC
  change r*A^2 < 3*k*d*(p-1)*q^2 at hS
  have hS1:=Nat.mul_lt_mul_of_pos_left hS (by decide:0 < (25:ℕ))
  have hV:r*(25*A^2) < r*((d*q)^2):=by nlinarith only[hC1,hS1]
  have hV2:=Nat.lt_of_mul_lt_mul_left hV
  have hEq:r*(p+q-1)+d*q=p*q+r*(p-1):=by
    dsimp[d]
    zify [show 1 ≤ p by omega,show 1 ≤ p+q by omega,hrp.le]
    ring
  have hEqA:r*(p+q-1)+A=p*q:=Nat.add_sub_of_le hLow.le
  have hLow2:r*(p-1) < d*q:=by omega
  have hA2:A+r*(p-1)=d*q:=by omega
  have h5A:5*A < d*q := by
    by_contra! h
    have H:=Nat.pow_le_pow_left h 2
    nlinarith only[H,hV2,Nat.zero_le (A^2)]
  have h4:4*d*q < 5*r*(p-1):=by nlinarith only[h5A,hA2]
  exact ⟨hV2,h4⟩

theorem thin_window199 {r p q k:ℕ}(hr:0 < r)(hrp:r < p)(hpq:p < q)
    (hK:4 ≤ k)(hD:240*k ≤ p-r)(hR:340*k ≤ r)
    (hLow:r*(p+q-1) < p*q)
    (hS:r*(p*q-r*(p+q-1))^2 < 3*k*(p-r)*(p-1)*q^2):
    36*(p*q-r*(p+q-1))^2 < ((p-r)*q)^2 ∧
    5*(p-r)*q < 6*r*(p-1) := by
  let d:=p-r
  let A:=p*q-r*(p+q-1)
  have he:p=r+d:=by dsimp[d];omega
  have hd:0 < d:=by dsimp[d];omega
  have hD1:240*k ≤ d:=hD
  have hJ:=Nat.mul_le_mul_right r hD1
  have hJ1:=Nat.mul_le_mul_left 36 hJ
  have hT:=Nat.mul_le_mul_right d hR
  have hT1:=Nat.mul_le_mul_left 3 hT
  have hC:108*k*(p-1) ≤ r*d:=by
    zify[show 1 ≤ p by omega] at hJ1 hT1 ⊢
    rw[he]
    push_cast
    nlinarith only[hJ1,hT1,Nat.zero_le k]
  have hC1:=Nat.mul_le_mul_right (d*q^2) hC
  change r*A^2 < 3*k*d*(p-1)*q^2 at hS
  have hS1:=Nat.mul_lt_mul_of_pos_left hS (by decide:0 < (36:ℕ))
  have hV:r*(36*A^2) < r*((d*q)^2):=by nlinarith only[hC1,hS1]
  have hV2:=Nat.lt_of_mul_lt_mul_left hV
  have hEq:r*(p+q-1)+d*q=p*q+r*(p-1):=by
    dsimp[d]
    zify [show 1 ≤ p by omega,show 1 ≤ p+q by omega,hrp.le]
    ring
  have hEqA:r*(p+q-1)+A=p*q:=Nat.add_sub_of_le hLow.le
  have hLow2:r*(p-1) < d*q:=by omega
  have hA2:A+r*(p-1)=d*q:=by omega
  have h6A:6*A < d*q := by
    by_contra! h
    have H:=Nat.pow_le_pow_left h 2
    nlinarith only[H,hV2,Nat.zero_le (A^2)]
  have h5:5*d*q < 6*r*(p-1):=by nlinarith only[h6A,hA2]
  exact ⟨hV2,h5⟩

end Pair78
open scoped BigOperators
namespace OMA.Cert195
private def primCarrier178 (r:ℕ):ℕ:=r^4+4*r^2+7*r+6
private def gapCarrier194 (d:ℕ):ℕ:=d^3+d^2+6*d-6
/-- Structurally recursive binary modular exponentiation. The
64-bit exponent cap easily covers all finite factor certificates. -/
private def modpowFuel194 (n a:ℕ) : ℕ→ℕ→ℕ
  | 0, _ => 1%n
  | fuel+1, e =>
    if e=0 then 1%n else
      let x:=modpowFuel194 n a fuel (e/2)
      if e%2=0 then (x*x)%n else (a*x*x)%n

private def modpow194 (n a e:ℕ):ℕ:=modpowFuel194 n a 64 e

private theorem modpowFuel_cast194 (n a fuel e:ℕ) (he:e<2^fuel):
    ((modpowFuel194 n a fuel e:ℕ):ZMod n)=(a:ZMod n)^e := by
  induction fuel generalizing e with
  | zero =>
    have E:e=0:=by simpa using he
    rw[E]
    simp[modpowFuel194,ZMod.natCast_mod]
  | succ fuel ih =>
    rw[modpowFuel194]
    by_cases h0:e=0
    · simp[h0,ZMod.natCast_mod]
    rw[if_neg h0]
    have hlt:e/2<2^fuel := by rw[Nat.div_lt_iff_lt_mul (by decide:0<2)];simpa[pow_succ] using he
    have H:=ih (e/2) hlt
    split_ifs with h1
    · rw[ZMod.natCast_mod,Nat.cast_mul,H,←pow_add]
      congr 1
      omega
    · rw[ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,H]
      calc
        _=(a:ZMod n)^(1+e/2+e/2):=by rw[pow_add,pow_add,pow_one]
        _=_:=by congr 1;omega

private theorem modpow_cast194 (n a e:ℕ)(he:e<2^64) :
    ((modpow194 n a e:ℕ):ZMod n)=(a:ZMod n)^e :=
  modpowFuel_cast194 n a 64 e he

private theorem modpow_lt194 {n:ℕ}(hn:0<n)(a e:ℕ):modpow194 n a e<n := by
  unfold modpow194
  rw[modpowFuel194]
  split_ifs <;> exact Nat.mod_lt _ hn

private theorem prime_mem_list194 {p:ℕ} (L:List ℕ)
    (hp:p.Prime)(hd:p∣L.prod)(hP:∀ t∈L,t.Prime):p∈L := by
  induction L with
  | nil=>exfalso;exact hp.not_dvd_one (by simpa only[List.prod_nil] using hd)
  | cons t L ih=>
    rw[List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · have E: p=t := (Nat.prime_dvd_prime_iff_eq hp (hP t List.mem_cons_self)).mp h
      rw[E]
      exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      apply ih h
      intro v hv
      exact hP v (List.mem_cons_of_mem _ hv)

private theorem pratt194 (n a:ℕ)(L:List ℕ)(hn:1<n)(hn64:n<2^64)
    (hF:L.prod=n-1)(hP:∀ t∈L,t.Prime)
    (ha:modpow194 n a (n-1)=1)
    (hb:∀ q∈L,modpow194 n a ((n-1)/q)≠1): n.Prime := by
  have he:n-1<2^64:=by omega
  apply lucas_primality n (a:ZMod n)
  · rw[←modpow_cast194 n a _ he,ha,Nat.cast_one]
  · intro q hq hqd H
    have hqL: q∈L:=prime_mem_list194 L hq (hF.symm ▸ hqd) hP
    have he2:(n-1)/q<2^64:=(Nat.div_le_self _ _).trans_lt he
    have H1:((modpow194 n a ((n-1)/q):ℕ):ZMod n)=((1:ℕ):ZMod n):=by rw[modpow_cast194 n a _ he2];simpa using H
    have H2:=(ZMod.natCast_eq_natCast_iff' _ _ _).mp H1
    rw[Nat.mod_eq_of_lt (modpow_lt194 (by omega) a _),Nat.mod_eq_of_lt hn] at H2
    exact hb q hqL H2


private def allP195 (P:ℕ→Prop) : List ℕ→Prop
  | [] => True
  | t::ts => P t ∧ allP195 P ts

private theorem allMem195 {P:ℕ→Prop}{L:List ℕ}(h:allP195 P L) :
    ∀ t∈L,P t := by
  induction L with
  | nil => simp
  | cons t L ih =>
    obtain ⟨H,T⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with hx|hx
    · rw[hx]
      exact H
    · exact ih T x hx

private theorem cert195 (n a:ℕ)(L:List ℕ)
    (hc:1<n ∧ n<2^64 ∧ L.prod=n-1 ∧ modpow194 n a (n-1)=1 ∧
      (∀ q∈L,modpow194 n a ((n-1)/q)≠1))
    (hP:allP195 Nat.Prime L):n.Prime :=
  pratt194 n a L hc.1 hc.2.1 hc.2.2.1 (allMem195 hP) hc.2.2.2.1 hc.2.2.2.2

private theorem c4111 : Nat.Prime 4111 := cert195 4111 12 [2, 3, 5, 137] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c4133 : Nat.Prime 4133 := cert195 4133 2 [2, 2, 1033] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c4201 : Nat.Prime 4201 := cert195 4201 11 [2, 2, 2, 3, 5, 5, 7] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c4243 : Nat.Prime 4243 := cert195 4243 2 [2, 3, 7, 101] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c4337 : Nat.Prime 4337 := cert195 4337 3 [2, 2, 2, 2, 271] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c4349 : Nat.Prime 4349 := cert195 4349 2 [2, 2, 1087] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c4373 : Nat.Prime 4373 := cert195 4373 2 [2, 2, 1093] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c4447 : Nat.Prime 4447 := cert195 4447 3 [2, 3, 3, 13, 19] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c4483 : Nat.Prime 4483 := cert195 4483 2 [2, 3, 3, 3, 83] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c4519 : Nat.Prime 4519 := cert195 4519 3 [2, 3, 3, 251] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c4561 : Nat.Prime 4561 := cert195 4561 11 [2, 2, 2, 2, 3, 5, 19] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c4649 : Nat.Prime 4649 := cert195 4649 3 [2, 2, 2, 7, 83] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c4679 : Nat.Prime 4679 := cert195 4679 11 [2, 2339] (by decide +kernel) ⟨by norm_num,by norm_num,True.intro⟩
private theorem c4759 : Nat.Prime 4759 := cert195 4759 3 [2, 3, 13, 61] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c4789 : Nat.Prime 4789 := cert195 4789 2 [2, 2, 3, 3, 7, 19] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c4801 : Nat.Prime 4801 := cert195 4801 7 [2, 2, 2, 2, 2, 2, 3, 5, 5] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c4909 : Nat.Prime 4909 := cert195 4909 6 [2, 2, 3, 409] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c4919 : Nat.Prime 4919 := cert195 4919 13 [2, 2459] (by decide +kernel) ⟨by norm_num,by norm_num,True.intro⟩
private theorem c4973 : Nat.Prime 4973 := cert195 4973 2 [2, 2, 11, 113] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c5011 : Nat.Prime 5011 := cert195 5011 2 [2, 3, 5, 167] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c5077 : Nat.Prime 5077 := cert195 5077 2 [2, 2, 3, 3, 3, 47] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c5099 : Nat.Prime 5099 := cert195 5099 2 [2, 2549] (by decide +kernel) ⟨by norm_num,by norm_num,True.intro⟩
private theorem c5189 : Nat.Prime 5189 := cert195 5189 2 [2, 2, 1297] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c5237 : Nat.Prime 5237 := cert195 5237 3 [2, 2, 7, 11, 17] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c5399 : Nat.Prime 5399 := cert195 5399 7 [2, 2699] (by decide +kernel) ⟨by norm_num,by norm_num,True.intro⟩
private theorem c5407 : Nat.Prime 5407 := cert195 5407 3 [2, 3, 17, 53] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c5437 : Nat.Prime 5437 := cert195 5437 5 [2, 2, 3, 3, 151] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c5779 : Nat.Prime 5779 := cert195 5779 2 [2, 3, 3, 3, 107] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c5813 : Nat.Prime 5813 := cert195 5813 2 [2, 2, 1453] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c6037 : Nat.Prime 6037 := cert195 6037 5 [2, 2, 3, 503] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c6113 : Nat.Prime 6113 := cert195 6113 3 [2, 2, 2, 2, 2, 191] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c6217 : Nat.Prime 6217 := cert195 6217 5 [2, 2, 2, 3, 7, 37] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c6491 : Nat.Prime 6491 := cert195 6491 2 [2, 5, 11, 59] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c6661 : Nat.Prime 6661 := cert195 6661 6 [2, 2, 3, 3, 5, 37] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c6691 : Nat.Prime 6691 := cert195 6691 2 [2, 3, 5, 223] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c6827 : Nat.Prime 6827 := cert195 6827 2 [2, 3413] (by decide +kernel) ⟨by norm_num,by norm_num,True.intro⟩
private theorem c6829 : Nat.Prime 6829 := cert195 6829 2 [2, 2, 3, 569] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c6833 : Nat.Prime 6833 := cert195 6833 3 [2, 2, 2, 2, 7, 61] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c6841 : Nat.Prime 6841 := cert195 6841 22 [2, 2, 2, 3, 3, 5, 19] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c6907 : Nat.Prime 6907 := cert195 6907 2 [2, 3, 1151] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c6959 : Nat.Prime 6959 := cert195 6959 7 [2, 7, 7, 71] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c6991 : Nat.Prime 6991 := cert195 6991 6 [2, 3, 5, 233] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c7019 : Nat.Prime 7019 := cert195 7019 2 [2, 11, 11, 29] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c7069 : Nat.Prime 7069 := cert195 7069 2 [2, 2, 3, 19, 31] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c7459 : Nat.Prime 7459 := cert195 7459 2 [2, 3, 11, 113] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c7573 : Nat.Prime 7573 := cert195 7573 2 [2, 2, 3, 631] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c7703 : Nat.Prime 7703 := cert195 7703 5 [2, 3851] (by decide +kernel) ⟨by norm_num,by norm_num,True.intro⟩
private theorem c7867 : Nat.Prime 7867 := cert195 7867 3 [2, 3, 3, 19, 23] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c8147 : Nat.Prime 8147 := cert195 8147 2 [2, 4073] (by decide +kernel) ⟨by norm_num,by norm_num,True.intro⟩
private theorem c8243 : Nat.Prime 8243 := cert195 8243 2 [2, 13, 317] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c8461 : Nat.Prime 8461 := cert195 8461 6 [2, 2, 3, 3, 5, 47] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c8527 : Nat.Prime 8527 := cert195 8527 5 [2, 3, 7, 7, 29] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c8629 : Nat.Prime 8629 := cert195 8629 6 [2, 2, 3, 719] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c8747 : Nat.Prime 8747 := cert195 8747 2 [2, 4373] (by decide +kernel) ⟨by norm_num,c4373,True.intro⟩
private theorem c9041 : Nat.Prime 9041 := cert195 9041 3 [2, 2, 2, 2, 5, 113] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c9157 : Nat.Prime 9157 := cert195 9157 6 [2, 2, 3, 7, 109] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c9277 : Nat.Prime 9277 := cert195 9277 5 [2, 2, 3, 773] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c9343 : Nat.Prime 9343 := cert195 9343 5 [2, 3, 3, 3, 173] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c9497 : Nat.Prime 9497 := cert195 9497 3 [2, 2, 2, 1187] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c9679 : Nat.Prime 9679 := cert195 9679 3 [2, 3, 1613] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c10159 : Nat.Prime 10159 := cert195 10159 3 [2, 3, 1693] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c10273 : Nat.Prime 10273 := cert195 10273 10 [2, 2, 2, 2, 2, 3, 107] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c10657 : Nat.Prime 10657 := cert195 10657 7 [2, 2, 2, 2, 2, 3, 3, 37] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c10771 : Nat.Prime 10771 := cert195 10771 3 [2, 3, 5, 359] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c10837 : Nat.Prime 10837 := cert195 10837 2 [2, 2, 3, 3, 7, 43] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c10853 : Nat.Prime 10853 := cert195 10853 2 [2, 2, 2713] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c10939 : Nat.Prime 10939 := cert195 10939 3 [2, 3, 1823] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c10987 : Nat.Prime 10987 := cert195 10987 2 [2, 3, 1831] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c11071 : Nat.Prime 11071 := cert195 11071 3 [2, 3, 3, 3, 5, 41] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c11131 : Nat.Prime 11131 := cert195 11131 2 [2, 3, 5, 7, 53] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c11731 : Nat.Prime 11731 := cert195 11731 3 [2, 3, 5, 17, 23] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c12109 : Nat.Prime 12109 := cert195 12109 6 [2, 2, 3, 1009] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c12227 : Nat.Prime 12227 := cert195 12227 2 [2, 6113] (by decide +kernel) ⟨by norm_num,c6113,True.intro⟩
private theorem c12301 : Nat.Prime 12301 := cert195 12301 2 [2, 2, 3, 5, 5, 41] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c12487 : Nat.Prime 12487 := cert195 12487 3 [2, 3, 2081] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c12641 : Nat.Prime 12641 := cert195 12641 3 [2, 2, 2, 2, 2, 5, 79] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c13037 : Nat.Prime 13037 := cert195 13037 2 [2, 2, 3259] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c13339 : Nat.Prime 13339 := cert195 13339 2 [2, 3, 3, 3, 13, 19] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c13477 : Nat.Prime 13477 := cert195 13477 2 [2, 2, 3, 1123] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c13613 : Nat.Prime 13613 := cert195 13613 2 [2, 2, 41, 83] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c13883 : Nat.Prime 13883 := cert195 13883 2 [2, 11, 631] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c13903 : Nat.Prime 13903 := cert195 13903 3 [2, 3, 7, 331] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c14461 : Nat.Prime 14461 := cert195 14461 2 [2, 2, 3, 5, 241] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c15101 : Nat.Prime 15101 := cert195 15101 2 [2, 2, 5, 5, 151] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c15391 : Nat.Prime 15391 := cert195 15391 12 [2, 3, 3, 3, 3, 5, 19] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c16091 : Nat.Prime 16091 := cert195 16091 6 [2, 5, 1609] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c16231 : Nat.Prime 16231 := cert195 16231 3 [2, 3, 5, 541] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c16249 : Nat.Prime 16249 := cert195 16249 17 [2, 2, 2, 3, 677] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c16369 : Nat.Prime 16369 := cert195 16369 7 [2, 2, 2, 2, 3, 11, 31] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c16477 : Nat.Prime 16477 := cert195 16477 2 [2, 2, 3, 1373] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c16487 : Nat.Prime 16487 := cert195 16487 5 [2, 8243] (by decide +kernel) ⟨by norm_num,c8243,True.intro⟩
private theorem c16931 : Nat.Prime 16931 := cert195 16931 2 [2, 5, 1693] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c17159 : Nat.Prime 17159 := cert195 17159 7 [2, 23, 373] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c17519 : Nat.Prime 17519 := cert195 17519 13 [2, 19, 461] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c17827 : Nat.Prime 17827 := cert195 17827 2 [2, 3, 2971] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c18013 : Nat.Prime 18013 := cert195 18013 2 [2, 2, 3, 19, 79] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c18149 : Nat.Prime 18149 := cert195 18149 2 [2, 2, 13, 349] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c18401 : Nat.Prime 18401 := cert195 18401 3 [2, 2, 2, 2, 2, 5, 5, 23] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c19157 : Nat.Prime 19157 := cert195 19157 2 [2, 2, 4789] (by decide +kernel) ⟨by norm_num,by norm_num,c4789,True.intro⟩
private theorem c19273 : Nat.Prime 19273 := cert195 19273 5 [2, 2, 2, 3, 11, 73] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c19531 : Nat.Prime 19531 := cert195 19531 13 [2, 3, 3, 5, 7, 31] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c19819 : Nat.Prime 19819 := cert195 19819 3 [2, 3, 3, 3, 367] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c20051 : Nat.Prime 20051 := cert195 20051 2 [2, 5, 5, 401] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c20161 : Nat.Prime 20161 := cert195 20161 13 [2, 2, 2, 2, 2, 2, 3, 3, 5, 7] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c21067 : Nat.Prime 21067 := cert195 21067 2 [2, 3, 3511] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c21487 : Nat.Prime 21487 := cert195 21487 3 [2, 3, 3581] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c22567 : Nat.Prime 22567 := cert195 22567 3 [2, 3, 3761] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c22639 : Nat.Prime 22639 := cert195 22639 6 [2, 3, 7, 7, 7, 11] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c23041 : Nat.Prime 23041 := cert195 23041 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c23557 : Nat.Prime 23557 := cert195 23557 5 [2, 2, 3, 13, 151] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c23917 : Nat.Prime 23917 := cert195 23917 2 [2, 2, 3, 1993] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c25841 : Nat.Prime 25841 := cert195 25841 3 [2, 2, 2, 2, 5, 17, 19] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c26113 : Nat.Prime 26113 := cert195 26113 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c26267 : Nat.Prime 26267 := cert195 26267 2 [2, 23, 571] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c26783 : Nat.Prime 26783 := cert195 26783 5 [2, 7, 1913] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c26951 : Nat.Prime 26951 := cert195 26951 7 [2, 5, 5, 7, 7, 11] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c27277 : Nat.Prime 27277 := cert195 27277 6 [2, 2, 3, 2273] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c27581 : Nat.Prime 27581 := cert195 27581 2 [2, 2, 5, 7, 197] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c28027 : Nat.Prime 28027 := cert195 28027 2 [2, 3, 3, 3, 3, 173] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c29207 : Nat.Prime 29207 := cert195 29207 5 [2, 17, 859] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c29401 : Nat.Prime 29401 := cert195 29401 13 [2, 2, 2, 3, 5, 5, 7, 7] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c30911 : Nat.Prime 30911 := cert195 30911 17 [2, 5, 11, 281] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c31543 : Nat.Prime 31543 := cert195 31543 3 [2, 3, 7, 751] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c32423 : Nat.Prime 32423 := cert195 32423 5 [2, 13, 29, 43] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c32971 : Nat.Prime 32971 := cert195 32971 11 [2, 3, 5, 7, 157] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c32983 : Nat.Prime 32983 := cert195 32983 3 [2, 3, 23, 239] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c33083 : Nat.Prime 33083 := cert195 33083 2 [2, 7, 17, 139] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c34319 : Nat.Prime 34319 := cert195 34319 19 [2, 17159] (by decide +kernel) ⟨by norm_num,c17159,True.intro⟩
private theorem c34499 : Nat.Prime 34499 := cert195 34499 2 [2, 47, 367] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c35677 : Nat.Prime 35677 := cert195 35677 2 [2, 2, 3, 3, 991] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c36637 : Nat.Prime 36637 := cert195 36637 5 [2, 2, 3, 43, 71] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c38861 : Nat.Prime 38861 := cert195 38861 14 [2, 2, 5, 29, 67] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c38993 : Nat.Prime 38993 := cert195 38993 3 [2, 2, 2, 2, 2437] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c39659 : Nat.Prime 39659 := cert195 39659 2 [2, 79, 251] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c39863 : Nat.Prime 39863 := cert195 39863 5 [2, 19, 1049] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c40543 : Nat.Prime 40543 := cert195 40543 3 [2, 3, 29, 233] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c41233 : Nat.Prime 41233 := cert195 41233 5 [2, 2, 2, 2, 3, 859] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c41669 : Nat.Prime 41669 := cert195 41669 2 [2, 2, 11, 947] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c42017 : Nat.Prime 42017 := cert195 42017 3 [2, 2, 2, 2, 2, 13, 101] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c43487 : Nat.Prime 43487 := cert195 43487 5 [2, 17, 1279] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c45077 : Nat.Prime 45077 := cert195 45077 2 [2, 2, 59, 191] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c45589 : Nat.Prime 45589 := cert195 45589 2 [2, 2, 3, 29, 131] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c47149 : Nat.Prime 47149 := cert195 47149 2 [2, 2, 3, 3929] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c47221 : Nat.Prime 47221 := cert195 47221 6 [2, 2, 3, 5, 787] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c47389 : Nat.Prime 47389 := cert195 47389 2 [2, 2, 3, 11, 359] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c48179 : Nat.Prime 48179 := cert195 48179 6 [2, 13, 17, 109] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c49603 : Nat.Prime 49603 := cert195 49603 3 [2, 3, 7, 1181] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c50021 : Nat.Prime 50021 := cert195 50021 2 [2, 2, 5, 41, 61] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c50111 : Nat.Prime 50111 := cert195 50111 17 [2, 5, 5011] (by decide +kernel) ⟨by norm_num,by norm_num,c5011,True.intro⟩
private theorem c50767 : Nat.Prime 50767 := cert195 50767 5 [2, 3, 8461] (by decide +kernel) ⟨by norm_num,by norm_num,c8461,True.intro⟩
private theorem c51683 : Nat.Prime 51683 := cert195 51683 2 [2, 25841] (by decide +kernel) ⟨by norm_num,c25841,True.intro⟩
private theorem c51907 : Nat.Prime 51907 := cert195 51907 11 [2, 3, 41, 211] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c53623 : Nat.Prime 53623 := cert195 53623 3 [2, 3, 3, 3, 3, 331] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c53831 : Nat.Prime 53831 := cert195 53831 7 [2, 5, 7, 769] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c55469 : Nat.Prime 55469 := cert195 55469 2 [2, 2, 7, 7, 283] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c55663 : Nat.Prime 55663 := cert195 55663 3 [2, 3, 9277] (by decide +kernel) ⟨by norm_num,by norm_num,c9277,True.intro⟩
private theorem c56843 : Nat.Prime 56843 := cert195 56843 2 [2, 97, 293] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c60127 : Nat.Prime 60127 := cert195 60127 3 [2, 3, 11, 911] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c61261 : Nat.Prime 61261 := cert195 61261 2 [2, 2, 3, 5, 1021] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c61469 : Nat.Prime 61469 := cert195 61469 2 [2, 2, 11, 11, 127] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c63331 : Nat.Prime 63331 := cert195 63331 2 [2, 3, 5, 2111] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c64817 : Nat.Prime 64817 := cert195 64817 3 [2, 2, 2, 2, 4051] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c65119 : Nat.Prime 65119 := cert195 65119 3 [2, 3, 10853] (by decide +kernel) ⟨by norm_num,by norm_num,c10853,True.intro⟩
private theorem c67129 : Nat.Prime 67129 := cert195 67129 7 [2, 2, 2, 3, 2797] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c68749 : Nat.Prime 68749 := cert195 68749 6 [2, 2, 3, 17, 337] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c70709 : Nat.Prime 70709 := cert195 70709 2 [2, 2, 11, 1607] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c72031 : Nat.Prime 72031 := cert195 72031 3 [2, 3, 5, 7, 7, 7, 7] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c77951 : Nat.Prime 77951 := cert195 77951 11 [2, 5, 5, 1559] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c82393 : Nat.Prime 82393 := cert195 82393 5 [2, 2, 2, 3, 3433] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c82483 : Nat.Prime 82483 := cert195 82483 2 [2, 3, 59, 233] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c83221 : Nat.Prime 83221 := cert195 83221 7 [2, 2, 3, 5, 19, 73] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c84509 : Nat.Prime 84509 := cert195 84509 2 [2, 2, 37, 571] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c84787 : Nat.Prime 84787 := cert195 84787 2 [2, 3, 13, 1087] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c85009 : Nat.Prime 85009 := cert195 85009 13 [2, 2, 2, 2, 3, 7, 11, 23] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c87121 : Nat.Prime 87121 := cert195 87121 7 [2, 2, 2, 2, 3, 3, 5, 11, 11] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c88237 : Nat.Prime 88237 := cert195 88237 2 [2, 2, 3, 3, 3, 19, 43] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c88661 : Nat.Prime 88661 := cert195 88661 2 [2, 2, 5, 11, 13, 31] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c89153 : Nat.Prime 89153 := cert195 89153 3 [2, 2, 2, 2, 2, 2, 7, 199] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c92251 : Nat.Prime 92251 := cert195 92251 2 [2, 3, 3, 5, 5, 5, 41] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c94153 : Nat.Prime 94153 := cert195 94153 5 [2, 2, 2, 3, 3923] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c95339 : Nat.Prime 95339 := cert195 95339 2 [2, 73, 653] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c97157 : Nat.Prime 97157 := cert195 97157 2 [2, 2, 107, 227] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c98443 : Nat.Prime 98443 := cert195 98443 2 [2, 3, 3, 3, 1823] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c99041 : Nat.Prime 99041 := cert195 99041 6 [2, 2, 2, 2, 2, 5, 619] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c99719 : Nat.Prime 99719 := cert195 99719 7 [2, 73, 683] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c100043 : Nat.Prime 100043 := cert195 100043 2 [2, 50021] (by decide +kernel) ⟨by norm_num,c50021,True.intro⟩
private theorem c101603 : Nat.Prime 101603 := cert195 101603 2 [2, 37, 1373] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c103549 : Nat.Prime 103549 := cert195 103549 2 [2, 2, 3, 8629] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c8629,True.intro⟩
private theorem c106963 : Nat.Prime 106963 := cert195 106963 3 [2, 3, 17827] (by decide +kernel) ⟨by norm_num,by norm_num,c17827,True.intro⟩
private theorem c109391 : Nat.Prime 109391 := cert195 109391 7 [2, 5, 10939] (by decide +kernel) ⟨by norm_num,by norm_num,c10939,True.intro⟩
private theorem c109751 : Nat.Prime 109751 := cert195 109751 11 [2, 5, 5, 5, 439] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c122321 : Nat.Prime 122321 := cert195 122321 6 [2, 2, 2, 2, 5, 11, 139] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c122939 : Nat.Prime 122939 := cert195 122939 2 [2, 61469] (by decide +kernel) ⟨by norm_num,c61469,True.intro⟩
private theorem c124769 : Nat.Prime 124769 := cert195 124769 3 [2, 2, 2, 2, 2, 7, 557] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c125591 : Nat.Prime 125591 := cert195 125591 11 [2, 5, 19, 661] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c132961 : Nat.Prime 132961 := cert195 132961 7 [2, 2, 2, 2, 2, 3, 5, 277] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c133831 : Nat.Prime 133831 := cert195 133831 3 [2, 3, 3, 5, 1487] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c134359 : Nat.Prime 134359 := cert195 134359 3 [2, 3, 7, 7, 457] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c139609 : Nat.Prime 139609 := cert195 139609 17 [2, 2, 2, 3, 3, 7, 277] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c140053 : Nat.Prime 140053 := cert195 140053 5 [2, 2, 3, 11, 1061] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c140071 : Nat.Prime 140071 := cert195 140071 30 [2, 3, 5, 7, 23, 29] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c140317 : Nat.Prime 140317 := cert195 140317 2 [2, 2, 3, 11, 1063] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c148021 : Nat.Prime 148021 := cert195 148021 6 [2, 2, 3, 5, 2467] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c149087 : Nat.Prime 149087 := cert195 149087 5 [2, 7, 23, 463] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c154061 : Nat.Prime 154061 := cert195 154061 3 [2, 2, 5, 7703] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c7703,True.intro⟩
private theorem c161971 : Nat.Prime 161971 := cert195 161971 10 [2, 3, 5, 5399] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c5399,True.intro⟩
private theorem c162287 : Nat.Prime 162287 := cert195 162287 5 [2, 53, 1531] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c163337 : Nat.Prime 163337 := cert195 163337 3 [2, 2, 2, 17, 1201] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c168491 : Nat.Prime 168491 := cert195 168491 2 [2, 5, 7, 29, 83] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c176161 : Nat.Prime 176161 := cert195 176161 7 [2, 2, 2, 2, 2, 3, 5, 367] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c177011 : Nat.Prime 177011 := cert195 177011 2 [2, 5, 31, 571] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c177323 : Nat.Prime 177323 := cert195 177323 2 [2, 88661] (by decide +kernel) ⟨by norm_num,c88661,True.intro⟩
private theorem c177907 : Nat.Prime 177907 := cert195 177907 2 [2, 3, 149, 199] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c178301 : Nat.Prime 178301 := cert195 178301 2 [2, 2, 5, 5, 1783] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c178531 : Nat.Prime 178531 := cert195 178531 10 [2, 3, 5, 11, 541] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c180379 : Nat.Prime 180379 := cert195 180379 2 [2, 3, 3, 11, 911] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c182431 : Nat.Prime 182431 := cert195 182431 3 [2, 3, 3, 5, 2027] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c186701 : Nat.Prime 186701 := cert195 186701 2 [2, 2, 5, 5, 1867] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c193181 : Nat.Prime 193181 := cert195 193181 2 [2, 2, 5, 13, 743] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c194653 : Nat.Prime 194653 := cert195 194653 2 [2, 2, 3, 3, 5407] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,c5407,True.intro⟩
private theorem c196087 : Nat.Prime 196087 := cert195 196087 5 [2, 3, 11, 2971] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c203207 : Nat.Prime 203207 := cert195 203207 5 [2, 101603] (by decide +kernel) ⟨by norm_num,c101603,True.intro⟩
private theorem c219503 : Nat.Prime 219503 := cert195 219503 5 [2, 109751] (by decide +kernel) ⟨by norm_num,c109751,True.intro⟩
private theorem c228737 : Nat.Prime 228737 := cert195 228737 3 [2, 2, 2, 2, 2, 2, 2, 1787] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c230819 : Nat.Prime 230819 := cert195 230819 2 [2, 7, 16487] (by decide +kernel) ⟨by norm_num,by norm_num,c16487,True.intro⟩
private theorem c231631 : Nat.Prime 231631 := cert195 231631 6 [2, 3, 5, 7, 1103] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c240043 : Nat.Prime 240043 := cert195 240043 3 [2, 3, 11, 3637] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c249539 : Nat.Prime 249539 := cert195 249539 2 [2, 124769] (by decide +kernel) ⟨by norm_num,c124769,True.intro⟩
private theorem c252731 : Nat.Prime 252731 := cert195 252731 10 [2, 5, 127, 199] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c265841 : Nat.Prime 265841 := cert195 265841 3 [2, 2, 2, 2, 5, 3323] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c280837 : Nat.Prime 280837 := cert195 280837 2 [2, 2, 3, 3, 29, 269] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c288551 : Nat.Prime 288551 := cert195 288551 14 [2, 5, 5, 29, 199] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c304457 : Nat.Prime 304457 := cert195 304457 3 [2, 2, 2, 19, 2003] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c308929 : Nat.Prime 308929 := cert195 308929 7 [2, 2, 2, 2, 2, 2, 3, 1609] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c317959 : Nat.Prime 317959 := cert195 317959 3 [2, 3, 197, 269] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c318473 : Nat.Prime 318473 := cert195 318473 10 [2, 2, 2, 7, 11, 11, 47] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c331213 : Nat.Prime 331213 := cert195 331213 2 [2, 2, 3, 7, 3943] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c352301 : Nat.Prime 352301 := cert195 352301 2 [2, 2, 5, 5, 13, 271] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c352949 : Nat.Prime 352949 := cert195 352949 2 [2, 2, 88237] (by decide +kernel) ⟨by norm_num,by norm_num,c88237,True.intro⟩
private theorem c362027 : Nat.Prime 362027 := cert195 362027 2 [2, 7, 19, 1361] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c367207 : Nat.Prime 367207 := cert195 367207 3 [2, 3, 7, 7, 1249] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c377873 : Nat.Prime 377873 := cert195 377873 3 [2, 2, 2, 2, 11, 19, 113] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c386363 : Nat.Prime 386363 := cert195 386363 2 [2, 193181] (by decide +kernel) ⟨by norm_num,c193181,True.intro⟩
private theorem c428147 : Nat.Prime 428147 := cert195 428147 2 [2, 19, 19, 593] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c435577 : Nat.Prime 435577 := cert195 435577 5 [2, 2, 2, 3, 18149] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,c18149,True.intro⟩
private theorem c438047 : Nat.Prime 438047 := cert195 438047 7 [2, 7, 67, 467] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c439007 : Nat.Prime 439007 := cert195 439007 5 [2, 219503] (by decide +kernel) ⟨by norm_num,c219503,True.intro⟩
private theorem c443423 : Nat.Prime 443423 := cert195 443423 5 [2, 7, 19, 1667] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c453527 : Nat.Prime 453527 := cert195 453527 5 [2, 17, 13339] (by decide +kernel) ⟨by norm_num,by norm_num,c13339,True.intro⟩
private theorem c470417 : Nat.Prime 470417 := cert195 470417 3 [2, 2, 2, 2, 29401] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,c29401,True.intro⟩
private theorem c478271 : Nat.Prime 478271 := cert195 478271 17 [2, 5, 13, 13, 283] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c488207 : Nat.Prime 488207 := cert195 488207 5 [2, 17, 83, 173] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c498691 : Nat.Prime 498691 := cert195 498691 3 [2, 3, 3, 3, 5, 1847] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c546859 : Nat.Prime 546859 := cert195 546859 3 [2, 3, 3, 3, 13, 19, 41] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c560093 : Nat.Prime 560093 := cert195 560093 2 [2, 2, 13, 10771] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c10771,True.intro⟩
private theorem c583171 : Nat.Prime 583171 := cert195 583171 3 [2, 3, 5, 7, 2777] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c599843 : Nat.Prime 599843 := cert195 599843 2 [2, 107, 2803] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c601333 : Nat.Prime 601333 := cert195 601333 2 [2, 2, 3, 50111] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c50111,True.intro⟩
private theorem c602951 : Nat.Prime 602951 := cert195 602951 13 [2, 5, 5, 31, 389] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c613609 : Nat.Prime 613609 := cert195 613609 7 [2, 2, 2, 3, 37, 691] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c636947 : Nat.Prime 636947 := cert195 636947 2 [2, 318473] (by decide +kernel) ⟨by norm_num,c318473,True.intro⟩
private theorem c655219 : Nat.Prime 655219 := cert195 655219 2 [2, 3, 3, 89, 409] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c656737 : Nat.Prime 656737 := cert195 656737 5 [2, 2, 2, 2, 2, 3, 6841] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,c6841,True.intro⟩
private theorem c673921 : Nat.Prime 673921 := cert195 673921 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 13] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c704603 : Nat.Prime 704603 := cert195 704603 2 [2, 352301] (by decide +kernel) ⟨by norm_num,c352301,True.intro⟩
private theorem c711629 : Nat.Prime 711629 := cert195 711629 2 [2, 2, 177907] (by decide +kernel) ⟨by norm_num,by norm_num,c177907,True.intro⟩
private theorem c714751 : Nat.Prime 714751 := cert195 714751 6 [2, 3, 5, 5, 5, 953] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c739331 : Nat.Prime 739331 := cert195 739331 2 [2, 5, 17, 4349] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c4349,True.intro⟩
private theorem c775343 : Nat.Prime 775343 := cert195 775343 5 [2, 139, 2789] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c782113 : Nat.Prime 782113 := cert195 782113 10 [2, 2, 2, 2, 2, 3, 8147] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,c8147,True.intro⟩
private theorem c826561 : Nat.Prime 826561 := cert195 826561 22 [2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 41] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c832211 : Nat.Prime 832211 := cert195 832211 2 [2, 5, 83221] (by decide +kernel) ⟨by norm_num,by norm_num,c83221,True.intro⟩
private theorem c849427 : Nat.Prime 849427 := cert195 849427 3 [2, 3, 67, 2113] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c901097 : Nat.Prime 901097 := cert195 901097 5 [2, 2, 2, 7, 16091] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,c16091,True.intro⟩
private theorem c925349 : Nat.Prime 925349 := cert195 925349 2 [2, 2, 73, 3169] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c952129 : Nat.Prime 952129 := cert195 952129 7 [2, 2, 2, 2, 2, 2, 3, 3, 3, 19, 29] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c961847 : Nat.Prime 961847 := cert195 961847 5 [2, 593, 811] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c962033 : Nat.Prime 962033 := cert195 962033 3 [2, 2, 2, 2, 60127] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,c60127,True.intro⟩
private theorem c980549 : Nat.Prime 980549 := cert195 980549 2 [2, 2, 29, 79, 107] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c991619 : Nat.Prime 991619 := cert195 991619 2 [2, 101, 4909] (by decide +kernel) ⟨by norm_num,by norm_num,c4909,True.intro⟩
private theorem c1051009 : Nat.Prime 1051009 := cert195 1051009 13 [2, 2, 2, 2, 2, 2, 2, 3, 7, 17, 23] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c1058657 : Nat.Prime 1058657 := cert195 1058657 3 [2, 2, 2, 2, 2, 33083] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,c33083,True.intro⟩
private theorem c1069807 : Nat.Prime 1069807 := cert195 1069807 3 [2, 3, 178301] (by decide +kernel) ⟨by norm_num,by norm_num,c178301,True.intro⟩
private theorem c1114273 : Nat.Prime 1114273 := cert195 1114273 5 [2, 2, 2, 2, 2, 3, 3, 53, 73] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c1120187 : Nat.Prime 1120187 := cert195 1120187 2 [2, 560093] (by decide +kernel) ⟨by norm_num,c560093,True.intro⟩
private theorem c1155001 : Nat.Prime 1155001 := cert195 1155001 23 [2, 2, 2, 3, 5, 5, 5, 5, 7, 11] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c1209757 : Nat.Prime 1209757 := cert195 1209757 5 [2, 2, 3, 73, 1381] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c1276147 : Nat.Prime 1276147 := cert195 1276147 2 [2, 3, 3, 31, 2287] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c1300463 : Nat.Prime 1300463 := cert195 1300463 5 [2, 691, 941] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c1305533 : Nat.Prime 1305533 := cert195 1305533 2 [2, 2, 17, 73, 263] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c1368989 : Nat.Prime 1368989 := cert195 1368989 2 [2, 2, 19, 18013] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c18013,True.intro⟩
private theorem c1398721 : Nat.Prime 1398721 := cert195 1398721 34 [2, 2, 2, 2, 2, 2, 3, 5, 31, 47] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c1409207 : Nat.Prime 1409207 := cert195 1409207 5 [2, 704603] (by decide +kernel) ⟨by norm_num,c704603,True.intro⟩
private theorem c1414181 : Nat.Prime 1414181 := cert195 1414181 2 [2, 2, 5, 70709] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c70709,True.intro⟩
private theorem c1450469 : Nat.Prime 1450469 := cert195 1450469 2 [2, 2, 113, 3209] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c1475701 : Nat.Prime 1475701 := cert195 1475701 2 [2, 2, 3, 5, 5, 4919] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,c4919,True.intro⟩
private theorem c1568179 : Nat.Prime 1568179 := cert195 1568179 3 [2, 3, 3, 87121] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c87121,True.intro⟩
private theorem c1732277 : Nat.Prime 1732277 := cert195 1732277 2 [2, 2, 7, 13, 4759] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,c4759,True.intro⟩
private theorem c1755713 : Nat.Prime 1755713 := cert195 1755713 5 [2, 2, 2, 2, 2, 2, 7, 3919] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c1764839 : Nat.Prime 1764839 := cert195 1764839 13 [2, 17, 51907] (by decide +kernel) ⟨by norm_num,by norm_num,c51907,True.intro⟩
private theorem c1851403 : Nat.Prime 1851403 := cert195 1851403 7 [2, 3, 7, 17, 2593] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c1943653 : Nat.Prime 1943653 := cert195 1943653 2 [2, 2, 3, 161971] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c161971,True.intro⟩
private theorem c2144843 : Nat.Prime 2144843 := cert195 2144843 2 [2, 7, 23, 6661] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c6661,True.intro⟩
private theorem c2195749 : Nat.Prime 2195749 := cert195 2195749 6 [2, 2, 3, 3, 3, 3, 3, 3, 3, 251] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c2257649 : Nat.Prime 2257649 := cert195 2257649 3 [2, 2, 2, 2, 149, 947] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c2273743 : Nat.Prime 2273743 := cert195 2273743 6 [2, 3, 3, 59, 2141] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c2385919 : Nat.Prime 2385919 := cert195 2385919 6 [2, 3, 3, 83, 1597] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c2482523 : Nat.Prime 2482523 := cert195 2482523 2 [2, 7, 177323] (by decide +kernel) ⟨by norm_num,by norm_num,c177323,True.intro⟩
private theorem c2491487 : Nat.Prime 2491487 := cert195 2491487 5 [2, 17, 127, 577] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c2618747 : Nat.Prime 2618747 := cert195 2618747 2 [2, 13, 47, 2143] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c2638697 : Nat.Prime 2638697 := cert195 2638697 3 [2, 2, 2, 193, 1709] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c2646733 : Nat.Prime 2646733 := cert195 2646733 2 [2, 2, 3, 11, 20051] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,c20051,True.intro⟩
private theorem c2691551 : Nat.Prime 2691551 := cert195 2691551 7 [2, 5, 5, 53831] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c53831,True.intro⟩
private theorem c2828363 : Nat.Prime 2828363 := cert195 2828363 2 [2, 1414181] (by decide +kernel) ⟨by norm_num,c1414181,True.intro⟩
private theorem c2851561 : Nat.Prime 2851561 := cert195 2851561 7 [2, 2, 2, 3, 3, 5, 89, 89] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c2887459 : Nat.Prime 2887459 := cert195 2887459 2 [2, 3, 7, 68749] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c68749,True.intro⟩
private theorem c2961773 : Nat.Prime 2961773 := cert195 2961773 2 [2, 2, 11, 83, 811] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c3067891 : Nat.Prime 3067891 := cert195 3067891 2 [2, 3, 5, 7, 7, 2087] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c3078503 : Nat.Prime 3078503 := cert195 3078503 7 [2, 7, 59, 3727] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c3112609 : Nat.Prime 3112609 := cert195 3112609 14 [2, 2, 2, 2, 2, 3, 32423] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,c32423,True.intro⟩
private theorem c3190093 : Nat.Prime 3190093 := cert195 3190093 6 [2, 2, 3, 265841] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c265841,True.intro⟩
private theorem c3191099 : Nat.Prime 3191099 := cert195 3191099 2 [2, 479, 3331] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c3343391 : Nat.Prime 3343391 := cert195 3343391 7 [2, 5, 17, 71, 277] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c3764107 : Nat.Prime 3764107 := cert195 3764107 2 [2, 3, 3, 17, 12301] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,c12301,True.intro⟩
private theorem c3815303 : Nat.Prime 3815303 := cert195 3815303 5 [2, 211, 9041] (by decide +kernel) ⟨by norm_num,by norm_num,c9041,True.intro⟩
private theorem c3904057 : Nat.Prime 3904057 := cert195 3904057 5 [2, 2, 2, 3, 3, 13, 43, 97] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c4250063 : Nat.Prime 4250063 := cert195 4250063 5 [2, 163, 13037] (by decide +kernel) ⟨by norm_num,by norm_num,c13037,True.intro⟩
private theorem c4258909 : Nat.Prime 4258909 := cert195 4258909 2 [2, 2, 3, 3, 17, 6959] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,c6959,True.intro⟩
private theorem c4279229 : Nat.Prime 4279229 := cert195 4279229 2 [2, 2, 1069807] (by decide +kernel) ⟨by norm_num,by norm_num,c1069807,True.intro⟩
private theorem c4341487 : Nat.Prime 4341487 := cert195 4341487 5 [2, 3, 197, 3673] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c4454083 : Nat.Prime 4454083 := cert195 4454083 2 [2, 3, 3, 3, 82483] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,c82483,True.intro⟩
private theorem c4512941 : Nat.Prime 4512941 := cert195 4512941 2 [2, 2, 5, 47, 4801] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,c4801,True.intro⟩
private theorem c4515299 : Nat.Prime 4515299 := cert195 4515299 2 [2, 2257649] (by decide +kernel) ⟨by norm_num,c2257649,True.intro⟩
private theorem c4679161 : Nat.Prime 4679161 := cert195 4679161 26 [2, 2, 2, 3, 5, 38993] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,c38993,True.intro⟩
private theorem c4772459 : Nat.Prime 4772459 := cert195 4772459 2 [2, 19, 125591] (by decide +kernel) ⟨by norm_num,by norm_num,c125591,True.intro⟩
private theorem c4965047 : Nat.Prime 4965047 := cert195 4965047 5 [2, 2482523] (by decide +kernel) ⟨by norm_num,c2482523,True.intro⟩
private theorem c5472799 : Nat.Prime 5472799 := cert195 5472799 3 [2, 3, 19, 61, 787] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c5656727 : Nat.Prime 5656727 := cert195 5656727 5 [2, 2828363] (by decide +kernel) ⟨by norm_num,c2828363,True.intro⟩
private theorem c5673851 : Nat.Prime 5673851 := cert195 5673851 6 [2, 5, 5, 7, 13, 29, 43] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c6007979 : Nat.Prime 6007979 := cert195 6007979 2 [2, 149, 20161] (by decide +kernel) ⟨by norm_num,by norm_num,c20161,True.intro⟩
private theorem c6066659 : Nat.Prime 6066659 := cert195 6066659 2 [2, 13, 353, 661] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c6166907 : Nat.Prime 6166907 := cert195 6166907 2 [2, 19, 162287] (by decide +kernel) ⟨by norm_num,by norm_num,c162287,True.intro⟩
private theorem c6382199 : Nat.Prime 6382199 := cert195 6382199 13 [2, 3191099] (by decide +kernel) ⟨by norm_num,c3191099,True.intro⟩
private theorem c6488609 : Nat.Prime 6488609 := cert195 6488609 3 [2, 2, 2, 2, 2, 7, 83, 349] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c6592603 : Nat.Prime 6592603 := cert195 6592603 2 [2, 3, 733, 1499] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c6686783 : Nat.Prime 6686783 := cert195 6686783 5 [2, 3343391] (by decide +kernel) ⟨by norm_num,c3343391,True.intro⟩
private theorem c7113461 : Nat.Prime 7113461 := cert195 7113461 2 [2, 2, 5, 179, 1987] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c7150417 : Nat.Prime 7150417 := cert195 7150417 5 [2, 2, 2, 2, 3, 7, 13, 1637] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c7894387 : Nat.Prime 7894387 := cert195 7894387 2 [2, 3, 3, 19, 41, 563] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c8194007 : Nat.Prime 8194007 := cert195 8194007 5 [2, 659, 6217] (by decide +kernel) ⟨by norm_num,by norm_num,c6217,True.intro⟩
private theorem c8613809 : Nat.Prime 8613809 := cert195 8613809 3 [2, 2, 2, 2, 7, 7, 10987] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,c10987,True.intro⟩
private theorem c8799913 : Nat.Prime 8799913 := cert195 8799913 7 [2, 2, 2, 3, 3, 11, 41, 271] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c9025883 : Nat.Prime 9025883 := cert195 9025883 2 [2, 4512941] (by decide +kernel) ⟨by norm_num,c4512941,True.intro⟩
private theorem c9183143 : Nat.Prime 9183143 := cert195 9183143 5 [2, 47, 211, 463] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c9351509 : Nat.Prime 9351509 := cert195 9351509 2 [2, 2, 1453, 1609] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c9544919 : Nat.Prime 9544919 := cert195 9544919 13 [2, 4772459] (by decide +kernel) ⟨by norm_num,c4772459,True.intro⟩
private theorem c10510091 : Nat.Prime 10510091 := cert195 10510091 2 [2, 5, 1051009] (by decide +kernel) ⟨by norm_num,by norm_num,c1051009,True.intro⟩
private theorem c10854803 : Nat.Prime 10854803 := cert195 10854803 2 [2, 7, 775343] (by decide +kernel) ⟨by norm_num,by norm_num,c775343,True.intro⟩
private theorem c11234077 : Nat.Prime 11234077 := cert195 11234077 2 [2, 2, 3, 7, 17, 7867] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,c7867,True.intro⟩
private theorem c11347703 : Nat.Prime 11347703 := cert195 11347703 5 [2, 5673851] (by decide +kernel) ⟨by norm_num,c5673851,True.intro⟩
private theorem c11562917 : Nat.Prime 11562917 := cert195 11562917 2 [2, 2, 61, 47389] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c47389,True.intro⟩
private theorem c11855303 : Nat.Prime 11855303 := cert195 11855303 5 [2, 227, 26113] (by decide +kernel) ⟨by norm_num,by norm_num,c26113,True.intro⟩
private theorem c12469423 : Nat.Prime 12469423 := cert195 12469423 3 [2, 3, 7, 7, 7, 73, 83] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c12624641 : Nat.Prime 12624641 := cert195 12624641 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 1409] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c13142299 : Nat.Prime 13142299 := cert195 13142299 2 [2, 3, 13, 168491] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c168491,True.intro⟩
private theorem c13468463 : Nat.Prime 13468463 := cert195 13468463 5 [2, 7, 962033] (by decide +kernel) ⟨by norm_num,by norm_num,c962033,True.intro⟩
private theorem c14724067 : Nat.Prime 14724067 := cert195 14724067 2 [2, 3, 7, 47, 7459] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,c7459,True.intro⟩
private theorem c15056429 : Nat.Prime 15056429 := cert195 15056429 2 [2, 2, 3764107] (by decide +kernel) ⟨by norm_num,by norm_num,c3764107,True.intro⟩
private theorem c15370571 : Nat.Prime 15370571 := cert195 15370571 2 [2, 5, 337, 4561] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c4561,True.intro⟩
private theorem c16720199 : Nat.Prime 16720199 := cert195 16720199 11 [2, 11, 353, 2153] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c17787323 : Nat.Prime 17787323 := cert195 17787323 2 [2, 7, 149, 8527] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c8527,True.intro⟩
private theorem c17933099 : Nat.Prime 17933099 := cert195 17933099 2 [2, 307, 29207] (by decide +kernel) ⟨by norm_num,by norm_num,c29207,True.intro⟩
private theorem c19171727 : Nat.Prime 19171727 := cert195 19171727 7 [2, 7, 29, 47221] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c47221,True.intro⟩
private theorem c19890083 : Nat.Prime 19890083 := cert195 19890083 2 [2, 71, 140071] (by decide +kernel) ⟨by norm_num,by norm_num,c140071,True.intro⟩
private theorem c22152359 : Nat.Prime 22152359 := cert195 22152359 11 [2, 23, 337, 1429] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c23070041 : Nat.Prime 23070041 := cert195 23070041 6 [2, 2, 2, 5, 7, 82393] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,c82393,True.intro⟩
private theorem c23184911 : Nat.Prime 23184911 := cert195 23184911 7 [2, 5, 7, 331213] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c331213,True.intro⟩
private theorem c24579983 : Nat.Prime 24579983 := cert195 24579983 7 [2, 7, 1755713] (by decide +kernel) ⟨by norm_num,by norm_num,c1755713,True.intro⟩
private theorem c25740581 : Nat.Prime 25740581 := cert195 25740581 2 [2, 2, 5, 89, 14461] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,c14461,True.intro⟩
private theorem c27211621 : Nat.Prime 27211621 := cert195 27211621 2 [2, 2, 3, 5, 453527] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,c453527,True.intro⟩
private theorem c27540157 : Nat.Prime 27540157 := cert195 27540157 2 [2, 2, 3, 7, 7, 7, 6691] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,c6691,True.intro⟩
private theorem c28084103 : Nat.Prime 28084103 := cert195 28084103 5 [2, 17, 229, 3607] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c29031749 : Nat.Prime 29031749 := cert195 29031749 2 [2, 2, 31, 257, 911] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c33279971 : Nat.Prime 33279971 := cert195 33279971 6 [2, 5, 73, 45589] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c45589,True.intro⟩
private theorem c33395447 : Nat.Prime 33395447 := cert195 33395447 5 [2, 7, 17, 140317] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c140317,True.intro⟩
private theorem c34365731 : Nat.Prime 34365731 := cert195 34365731 2 [2, 5, 7, 53, 59, 157] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c36919661 : Nat.Prime 36919661 := cert195 36919661 2 [2, 2, 5, 19, 97157] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,c97157,True.intro⟩
private theorem c38266523 : Nat.Prime 38266523 := cert195 38266523 5 [2, 7, 233, 11731] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c11731,True.intro⟩
private theorem c39274031 : Nat.Prime 39274031 := cert195 39274031 11 [2, 5, 449, 8747] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c8747,True.intro⟩
private theorem c39402443 : Nat.Prime 39402443 := cert195 39402443 2 [2, 59, 131, 2549] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c41758421 : Nat.Prime 41758421 := cert195 41758421 3 [2, 2, 5, 11, 67, 2833] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c44170883 : Nat.Prime 44170883 := cert195 44170883 2 [2, 7, 47, 67129] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c67129,True.intro⟩
private theorem c44433673 : Nat.Prime 44433673 := cert195 44433673 5 [2, 2, 2, 3, 1851403] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,c1851403,True.intro⟩
private theorem c45748229 : Nat.Prime 45748229 := cert195 45748229 2 [2, 2, 2243, 5099] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c5099,True.intro⟩
private theorem c46692983 : Nat.Prime 46692983 := cert195 46692983 5 [2, 7, 7, 17, 28027] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,c28027,True.intro⟩
private theorem c49309307 : Nat.Prime 49309307 := cert195 49309307 2 [2, 41, 601333] (by decide +kernel) ⟨by norm_num,by norm_num,c601333,True.intro⟩
private theorem c50644787 : Nat.Prime 50644787 := cert195 50644787 2 [2, 37, 37, 53, 349] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c52021583 : Nat.Prime 52021583 := cert195 52021583 5 [2, 19, 1368989] (by decide +kernel) ⟨by norm_num,by norm_num,c1368989,True.intro⟩
private theorem c52213411 : Nat.Prime 52213411 := cert195 52213411 2 [2, 3, 3, 3, 3, 3, 5, 21487] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,c21487,True.intro⟩
private theorem c53414243 : Nat.Prime 53414243 := cert195 53414243 2 [2, 7, 3815303] (by decide +kernel) ⟨by norm_num,by norm_num,c3815303,True.intro⟩
private theorem c54802817 : Nat.Prime 54802817 := cert195 54802817 3 [2, 2, 2, 2, 2, 2, 2, 428147] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,c428147,True.intro⟩
private theorem c55260841 : Nat.Prime 55260841 := cert195 55260841 7 [2, 2, 2, 3, 5, 139, 3313] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c57558469 : Nat.Prime 57558469 := cert195 57558469 2 [2, 2, 3, 11, 269, 1621] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c61480379 : Nat.Prime 61480379 := cert195 61480379 2 [2, 31, 991619] (by decide +kernel) ⟨by norm_num,by norm_num,c991619,True.intro⟩
private theorem c68087423 : Nat.Prime 68087423 := cert195 68087423 5 [2, 13, 2618747] (by decide +kernel) ⟨by norm_num,by norm_num,c2618747,True.intro⟩
private theorem c68731463 : Nat.Prime 68731463 := cert195 68731463 5 [2, 34365731] (by decide +kernel) ⟨by norm_num,c34365731,True.intro⟩
private theorem c70412231 : Nat.Prime 70412231 := cert195 70412231 7 [2, 5, 7, 859, 1171] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c72430541 : Nat.Prime 72430541 := cert195 72430541 10 [2, 2, 5, 7, 13, 17, 2341] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c73839323 : Nat.Prime 73839323 := cert195 73839323 2 [2, 36919661] (by decide +kernel) ⟨by norm_num,c36919661,True.intro⟩
private theorem c78496889 : Nat.Prime 78496889 := cert195 78496889 3 [2, 2, 2, 17, 163, 3541] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c79194179 : Nat.Prime 79194179 := cert195 79194179 2 [2, 7, 5656727] (by decide +kernel) ⟨by norm_num,by norm_num,c5656727,True.intro⟩
private theorem c83516843 : Nat.Prime 83516843 := cert195 83516843 2 [2, 41758421] (by decide +kernel) ⟨by norm_num,c41758421,True.intro⟩
private theorem c84801863 : Nat.Prime 84801863 := cert195 84801863 5 [2, 97, 271, 1613] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c90789563 : Nat.Prime 90789563 := cert195 90789563 2 [2, 19, 941, 2539] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c92682143 : Nat.Prime 92682143 := cert195 92682143 5 [2, 7, 97, 139, 491] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c96561149 : Nat.Prime 96561149 := cert195 96561149 2 [2, 2, 127, 131, 1451] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c98225423 : Nat.Prime 98225423 := cert195 98225423 5 [2, 17, 31, 41, 2273] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c98902439 : Nat.Prime 98902439 := cert195 98902439 11 [2, 23, 523, 4111] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c4111,True.intro⟩
private theorem c100168529 : Nat.Prime 100168529 := cert195 100168529 3 [2, 2, 2, 2, 149, 42017] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,c42017,True.intro⟩
private theorem c113444977 : Nat.Prime 113444977 := cert195 113444977 5 [2, 2, 2, 2, 3, 523, 4519] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,c4519,True.intro⟩
private theorem c133582409 : Nat.Prime 133582409 := cert195 133582409 3 [2, 2, 2, 73, 228737] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,c228737,True.intro⟩
private theorem c142145963 : Nat.Prime 142145963 := cert195 142145963 2 [2, 7, 7, 1450469] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c1450469,True.intro⟩
private theorem c144861083 : Nat.Prime 144861083 := cert195 144861083 2 [2, 72430541] (by decide +kernel) ⟨by norm_num,c72430541,True.intro⟩
private theorem c147610559 : Nat.Prime 147610559 := cert195 147610559 13 [2, 17, 4341487] (by decide +kernel) ⟨by norm_num,by norm_num,c4341487,True.intro⟩
private theorem c156067283 : Nat.Prime 156067283 := cert195 156067283 2 [2, 7, 23, 251, 1931] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c161880839 : Nat.Prime 161880839 := cert195 161880839 7 [2, 7, 11562917] (by decide +kernel) ⟨by norm_num,by norm_num,c11562917,True.intro⟩
private theorem c189831563 : Nat.Prime 189831563 := cert195 189831563 2 [2, 6827, 13903] (by decide +kernel) ⟨by norm_num,c6827,c13903,True.intro⟩
private theorem c193122299 : Nat.Prime 193122299 := cert195 193122299 2 [2, 96561149] (by decide +kernel) ⟨by norm_num,c96561149,True.intro⟩
private theorem c196450847 : Nat.Prime 196450847 := cert195 196450847 5 [2, 98225423] (by decide +kernel) ⟨by norm_num,c98225423,True.intro⟩
private theorem c200455349 : Nat.Prime 200455349 := cert195 200455349 2 [2, 2, 593, 84509] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c84509,True.intro⟩
private theorem c206665523 : Nat.Prime 206665523 := cert195 206665523 5 [2, 7, 71, 257, 809] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c210147479 : Nat.Prime 210147479 := cert195 210147479 11 [2, 859, 122321] (by decide +kernel) ⟨by norm_num,by norm_num,c122321,True.intro⟩
private theorem c231863507 : Nat.Prime 231863507 := cert195 231863507 2 [2, 7, 23, 103, 6991] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,c6991,True.intro⟩
private theorem c251063387 : Nat.Prime 251063387 := cert195 251063387 2 [2, 7, 17933099] (by decide +kernel) ⟨by norm_num,by norm_num,c17933099,True.intro⟩
private theorem c259030703 : Nat.Prime 259030703 := cert195 259030703 5 [2, 7, 41, 593, 761] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c267164819 : Nat.Prime 267164819 := cert195 267164819 2 [2, 133582409] (by decide +kernel) ⟨by norm_num,c133582409,True.intro⟩
private theorem c292585247 : Nat.Prime 292585247 := cert195 292585247 5 [2, 47, 3112609] (by decide +kernel) ⟨by norm_num,by norm_num,c3112609,True.intro⟩
private theorem c328919183 : Nat.Prime 328919183 := cert195 328919183 5 [2, 23, 7150417] (by decide +kernel) ⟨by norm_num,by norm_num,c7150417,True.intro⟩
private theorem c353088443 : Nat.Prime 353088443 := cert195 353088443 2 [2, 7, 3691, 6833] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c6833,True.intro⟩
private theorem c358060139 : Nat.Prime 358060139 := cert195 358060139 2 [2, 359, 498691] (by decide +kernel) ⟨by norm_num,by norm_num,c498691,True.intro⟩
private theorem c373254803 : Nat.Prime 373254803 := cert195 373254803 2 [2, 349, 661, 809] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c378413603 : Nat.Prime 378413603 := cert195 378413603 2 [2, 7, 293, 92251] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c92251,True.intro⟩
private theorem c404921663 : Nat.Prime 404921663 := cert195 404921663 5 [2, 71, 2851561] (by decide +kernel) ⟨by norm_num,by norm_num,c2851561,True.intro⟩
private theorem c416928779 : Nat.Prime 416928779 := cert195 416928779 2 [2, 7, 61, 488207] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c488207,True.intro⟩
private theorem c467536259 : Nat.Prime 467536259 := cert195 467536259 2 [2, 7, 33395447] (by decide +kernel) ⟨by norm_num,by norm_num,c33395447,True.intro⟩
private theorem c479572343 : Nat.Prime 479572343 := cert195 479572343 5 [2, 653, 367207] (by decide +kernel) ⟨by norm_num,by norm_num,c367207,True.intro⟩
private theorem c481425281 : Nat.Prime 481425281 := cert195 481425281 6 [2, 2, 2, 2, 2, 2, 2, 5, 7, 41, 2621] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c516916403 : Nat.Prime 516916403 := cert195 516916403 2 [2, 431, 521, 1151] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c536294267 : Nat.Prime 536294267 := cert195 536294267 2 [2, 19, 23, 613609] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c613609,True.intro⟩
private theorem c583379543 : Nat.Prime 583379543 := cert195 583379543 5 [2, 241, 859, 1409] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c640475207 : Nat.Prime 640475207 := cert195 640475207 5 [2, 7, 45748229] (by decide +kernel) ⟨by norm_num,by norm_num,c45748229,True.intro⟩
private theorem c671010341 : Nat.Prime 671010341 := cert195 671010341 3 [2, 2, 5, 7, 11, 11, 11, 13, 277] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c709027019 : Nat.Prime 709027019 := cert195 709027019 2 [2, 7, 50644787] (by decide +kernel) ⟨by norm_num,by norm_num,c50644787,True.intro⟩
private theorem c724896863 : Nat.Prime 724896863 := cert195 724896863 5 [2, 73, 4965047] (by decide +kernel) ⟨by norm_num,by norm_num,c4965047,True.intro⟩
private theorem c732919823 : Nat.Prime 732919823 := cert195 732919823 5 [2, 3539, 103549] (by decide +kernel) ⟨by norm_num,by norm_num,c103549,True.intro⟩
private theorem c765603623 : Nat.Prime 765603623 := cert195 765603623 5 [2, 7, 23, 809, 2939] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c833857559 : Nat.Prime 833857559 := cert195 833857559 13 [2, 416928779] (by decide +kernel) ⟨by norm_num,c416928779,True.intro⟩
private theorem c860462783 : Nat.Prime 860462783 := cert195 860462783 5 [2, 149, 2887459] (by decide +kernel) ⟨by norm_num,by norm_num,c2887459,True.intro⟩
private theorem c869455343 : Nat.Prime 869455343 := cert195 869455343 5 [2, 7, 103, 602951] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c602951,True.intro⟩
private theorem c953223923 : Nat.Prime 953223923 := cert195 953223923 2 [2, 7, 68087423] (by decide +kernel) ⟨by norm_num,by norm_num,c68087423,True.intro⟩
private theorem c962850563 : Nat.Prime 962850563 := cert195 962850563 2 [2, 481425281] (by decide +kernel) ⟨by norm_num,c481425281,True.intro⟩
private theorem c1104504383 : Nat.Prime 1104504383 := cert195 1104504383 5 [2, 17, 29, 1120187] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c1120187,True.intro⟩
private theorem c1136562887 : Nat.Prime 1136562887 := cert195 1136562887 5 [2, 41, 1279, 10837] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c10837,True.intro⟩
private theorem c1147385303 : Nat.Prime 1147385303 := cert195 1147385303 5 [2, 7, 463, 177011] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c177011,True.intro⟩
private theorem c1169235803 : Nat.Prime 1169235803 := cert195 1169235803 5 [2, 7, 83516843] (by decide +kernel) ⟨by norm_num,by norm_num,c83516843,True.intro⟩
private theorem c1191361967 : Nat.Prime 1191361967 := cert195 1191361967 5 [2, 71, 229, 36637] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c36637,True.intro⟩
private theorem c1202528963 : Nat.Prime 1202528963 := cert195 1202528963 5 [2, 19, 887, 35677] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c35677,True.intro⟩
private theorem c1225071863 : Nat.Prime 1225071863 := cert195 1225071863 5 [2, 7, 23, 1069, 3559] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private theorem c1306188227 : Nat.Prime 1306188227 := cert195 1306188227 2 [2, 7, 97, 961847] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,c961847,True.intro⟩
private theorem c1342020683 : Nat.Prime 1342020683 := cert195 1342020683 2 [2, 671010341] (by decide +kernel) ⟨by norm_num,c671010341,True.intro⟩
private theorem c1354108859 : Nat.Prime 1354108859 := cert195 1354108859 2 [2, 233, 811, 3583] (by decide +kernel) ⟨by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩
private def factors194 : Array (List ℕ) := #[
  [2, 3, 47],
  [2, 3, 17, 19],
  [2, 3, 7, 149],
  [2, 3, 2423],
  [2, 3, 4679],
  [2, 3, 23, 349],
  [2, 3, 11, 1153],
  [2, 3, 13, 1451],
  [2, 3, 26783],
  [2, 3, 7, 5237],
  [2, 3, 53, 919],
  [2, 3, 233, 271],
  [2, 3, 181, 443],
  [2, 3, 100043],
  [2, 3, 122939],
  [2, 3, 149087],
  [2, 3, 7, 7, 7, 521],
  [2, 3, 11, 19273],
  [2, 3, 17, 107, 137],
  [2, 3, 353, 823],
  [2, 3, 13, 19, 1361],
  [2, 3, 386363],
  [2, 3, 173, 2551],
  [2, 3, 7, 101, 709],
  [2, 3, 29, 19531],
  [2, 3, 636947],
  [2, 3, 311, 2293],
  [2, 3, 59, 13477],
  [2, 3, 11, 23, 3491],
  [2, 3, 101, 9679],
  [2, 3, 7, 154061],
  [2, 3, 43, 27581],
  [2, 3, 1300463],
  [2, 3, 13, 109391],
  [2, 3, 829, 1871],
  [2, 3, 17, 37, 2683],
  [2, 3, 317, 5779],
  [2, 3, 7, 467, 607],
  [2, 3, 2144843],
  [2, 3, 11, 19, 11071],
  [2, 3, 2491487],
  [2, 3, 1567, 1709],
  [2, 3, 641, 4483],
  [2, 3, 3078503],
  [2, 3, 7, 470417],
  [2, 3, 73, 48179],
  [2, 3, 13, 288551],
  [2, 3, 47, 85009],
  [2, 3, 4250063],
  [2, 3, 4515299],
  [2, 3, 11, 435577],
  [2, 3, 7, 23, 31543],
  [2, 3, 17, 359, 881],
  [2, 3, 29, 196087],
  [2, 3, 6007979],
  [2, 3, 281, 22567],
  [2, 3, 6686783],
  [2, 3, 127, 55469],
  [2, 3, 7, 19, 197, 283],
  [2, 3, 13, 599843],
  [2, 3, 8194007],
  [2, 3, 11, 782113],
  [2, 3, 9025883],
  [2, 3, 53, 178531],
  [2, 3, 71, 139609],
  [2, 3, 7, 7, 421, 503],
  [2, 3, 10854803],
  [2, 3, 11347703],
  [2, 3, 11855303],
  [2, 3, 17, 103, 7069],
  [2, 3, 3557, 3631],
  [2, 3, 13468463],
  [2, 3, 7, 11, 13, 37, 379],
  [2, 3, 83, 176161],
  [2, 3, 23, 43, 15391],
  [2, 3, 107, 148021],
  [2, 3, 1303, 12641],
  [2, 3, 19, 901097],
  [2, 3, 17787323],
  [2, 3, 7, 2638697],
  [2, 3, 19171727],
  [2, 3, 19890083],
  [2, 3, 29, 811, 877],
  [2, 3, 11, 1943653],
  [2, 3, 22152359],
  [2, 3, 13, 1764839],
  [2, 3, 7, 17, 17, 59, 199],
  [2, 3, 24579983],
  [2, 3, 353, 72031],
  [2, 3, 631, 41669],
  [2, 3, 2909, 9343],
  [2, 3, 28084103],
  [2, 3, 2131, 13613],
  [2, 3, 7, 4279229],
  [2, 3, 11, 11, 47, 5437],
  [2, 3, 251, 317, 401],
  [2, 3, 19, 1732277],
  [2, 3, 23, 1475701],
  [2, 3, 13, 2691551],
  [2, 3, 383, 94153],
  [2, 3, 7, 107, 49603],
  [2, 3, 38266523],
  [2, 3, 39402443],
  [2, 3, 17, 2385919],
  [2, 3, 641, 65119],
  [2, 3, 11, 3904057],
  [2, 3, 44170883],
  [2, 3, 7, 6488609],
  [2, 3, 46692983],
  [2, 3, 37, 691, 1877],
  [2, 3, 49309307],
  [2, 3, 13, 29, 134359],
  [2, 3, 52021583],
  [2, 3, 53414243],
  [2, 3, 7, 7, 439, 2549],
  [2, 3, 19, 2961773],
  [2, 3, 11, 53, 99041],
  [2, 3, 43, 277, 4973],
  [2, 3, 73, 832211],
  [2, 3, 2957, 21067],
  [2, 3, 17, 23, 163337],
  [2, 3, 7, 9351509],
  [2, 3, 4133, 16231],
  [2, 3, 68731463],
  [2, 3, 13, 101, 53623],
  [2, 3, 107, 673921],
  [2, 3, 73839323],
  [2, 3, 11, 1759, 3907],
  [2, 3, 7, 631, 17519],
  [2, 3, 79194179],
  [2, 3, 101, 317, 2531],
  [2, 3, 229, 362027],
  [2, 3, 84801863],
  [2, 3, 881, 98443],
  [2, 3, 19, 151, 30911],
  [2, 3, 7, 71, 182431],
  [2, 3, 92682143],
  [2, 3, 13, 13, 17, 32971],
  [2, 3, 11, 8799913],
  [2, 3, 98902439],
  [2, 3, 29, 313, 11131],
  [2, 3, 47, 2195749],
  [2, 3, 7, 15056429],
  [2, 3, 23, 4679161],
  [2, 3, 1933, 56843],
  [2, 3, 59, 157, 12109],
  [2, 3, 37, 37, 241, 347],
  [2, 3, 239, 433, 1129],
  [2, 3, 197, 607, 997],
  [2, 3, 7, 11, 883, 1789],
  [2, 3, 13, 9544919],
  [2, 3, 149, 849427],
  [2, 3, 197, 655219],
  [2, 3, 19, 499, 13883],
  [2, 3, 17, 7894387],
  [2, 3, 137, 307, 3253],
  [2, 3, 7, 83, 240043],
  [2, 3, 142145963],
  [2, 3, 144861083],
  [2, 3, 147610559],
  [2, 3, 11, 43, 317959],
  [2, 3, 349, 439007],
  [2, 3, 156067283],
  [2, 3, 7, 7, 13, 249539],
  [2, 3, 161880839],
  [2, 3, 251, 656737],
  [2, 3, 23, 431, 16931],
  [2, 3, 293, 583171],
  [2, 3, 1951, 89153],
  [2, 3, 29, 53, 229, 503],
  [2, 3, 7, 25740581],
  [2, 3, 11, 17, 980549],
  [2, 3, 19, 103, 95339],
  [2, 3, 189831563],
  [2, 3, 193122299],
  [2, 3, 196450847],
  [2, 3, 13, 15370571],
  [2, 3, 7, 29031749],
  [2, 3, 206665523],
  [2, 3, 210147479],
  [2, 3, 1607, 132961],
  [2, 3, 1069, 203207],
  [2, 3, 11, 107, 373, 503],
  [2, 3, 37, 6066659],
  [2, 3, 7, 127, 353, 727],
  [2, 3, 231863507],
  [2, 3, 839, 280837],
  [2, 3, 6037, 39659],
  [2, 3, 17, 47, 304457],
  [2, 3, 13, 23, 826561],
  [2, 3, 251063387],
  [2, 3, 7, 19, 73, 26267],
  [2, 3, 259030703],
  [2, 3, 11, 181, 229, 577],
  [2, 3, 267164819],
  [2, 3, 173, 1568179],
  [2, 3, 211, 1305533],
  [2, 3, 251, 1114273],
  [2, 3, 7, 29, 1398721],
  [2, 3, 4447, 64817],
  [2, 3, 292585247],
  [2, 3, 6829, 43487],
  [2, 3, 13, 23184911],
  [2, 3, 43, 7113461],
  [2, 3, 11, 59, 478271],
  [2, 3, 7, 17, 2646733],
  [2, 3, 71, 277, 16249],
  [2, 3, 107, 1031, 2939],
  [2, 3, 328919183],
  [2, 3, 883, 377873],
  [2, 3, 19, 2579, 6907],
  [2, 3, 269, 1276147],
  [2, 3, 7, 7, 23, 308929],
  [2, 3, 353088443],
  [2, 3, 358060139],
  [2, 3, 11, 11, 13, 230819],
  [2, 3, 5813, 63331],
  [2, 3, 373254803],
  [2, 3, 378413603],
  [2, 3, 7, 54802817],
  [2, 3, 37, 10510091],
  [2, 3, 4649, 84787],
  [2, 3, 17, 53, 443423],
  [2, 3, 404921663],
  [2, 3, 431, 952129],
  [2, 3, 101, 811, 5077],
  [2, 3, 7, 11, 5472799],
  [2, 3, 29, 14724067],
  [2, 3, 13, 33279971],
  [2, 3, 19, 23070041],
  [2, 3, 16477, 26951],
  [2, 3, 101, 4454083],
  [2, 3, 107, 4258909],
  [2, 3, 7, 6491, 10159],
  [2, 3, 467536259],
  [2, 3, 23, 47, 438047],
  [2, 3, 479572343],
  [2, 3, 11, 4649, 9497],
  [2, 3, 349, 1409207],
  [2, 3, 17, 83, 352949],
  [2, 3, 7, 311, 231631],
  [2, 3, 13, 39274031],
  [2, 3, 516916403],
  [2, 3, 2803, 186701],
  [2, 3, 233, 2273743],
  [2, 3, 536294267],
  [2, 3, 43, 12624641],
  [2, 3, 7, 78496889],
  [2, 3, 11, 19, 19, 140053],
  [2, 3, 12487, 45077],
  [2, 3, 797, 714751],
  [2, 3, 12227, 47149],
  [2, 3, 583379543],
  [2, 3, 7573, 77951],
  [2, 3, 7, 13, 401, 16369],
  [2, 3, 197, 3067891],
  [2, 3, 17, 29, 587, 2113],
  [2, 3, 37, 16720199],
  [2, 3, 23, 27211621],
  [2, 3, 11, 57558469],
  [2, 3, 640475207],
  [2, 3, 7, 7, 2593, 5099],
  [2, 3, 619, 1058657],
  [2, 3, 59, 11234077],
  [2, 3, 73, 9183143],
  [2, 3, 587, 1155001],
  [2, 3, 2713, 252731],
  [2, 3, 13, 19, 541, 5189],
  [2, 3, 7, 100168529],
  [2, 3, 709027019],
  [2, 3, 11, 487, 133831],
  [2, 3, 724896863],
  [2, 3, 732919823],
  [2, 3, 17, 4243, 10273],
  [2, 3, 277, 809, 3343],
  [2, 3, 7, 53, 103, 19819],
  [2, 3, 765603623],
  [2, 3, 71, 569, 19157],
  [2, 3, 4337, 180379],
  [2, 3, 23041, 34319],
  [2, 3, 13, 61480379],
  [2, 3, 11, 23, 1583, 2017],
  [2, 3, 7, 47, 271, 9157],
  [2, 3, 23917, 34499],
  [2, 3, 833857559],
  [2, 3, 29, 151, 199, 967],
  [2, 3, 19, 419, 106963],
  [2, 3, 860462783],
  [2, 3, 869455343],
  [2, 3, 7, 43, 107, 27277],
  [2, 3, 17, 52213411],
  [2, 3, 1213, 739331],
  [2, 3, 11, 137, 727, 827],
  [2, 3, 13, 70412231],
  [2, 3, 37, 449, 55663],
  [2, 3, 18401, 50767],
  [2, 3, 7, 3469, 38861],
  [2, 3, 953223923],
  [2, 3, 962850563],
  [2, 3, 1051, 925349],
  [2, 3, 149, 6592603],
  [2, 3, 311, 3190093],
  [2, 3, 157, 6382199],
  [2, 3, 7, 11, 13142299],
  [2, 3, 23, 44433673],
  [2, 3, 19, 1051, 51683],
  [2, 3, 13, 13, 6166907],
  [2, 3, 17, 1553, 39863],
  [2, 3, 10657, 99719],
  [2, 3, 887, 1209757],
  [2, 3, 7, 7, 701, 31543],
  [2, 3, 127, 8613809],
  [2, 3, 1104504383],
  [2, 3, 1567, 711629],
  [2, 3, 11, 29, 107, 32983],
  [2, 3, 1136562887],
  [2, 3, 1147385303],
  [2, 3, 7, 4013, 41233],
  [2, 3, 1169235803],
  [2, 3, 13, 90789563],
  [2, 3, 1191361967],
  [2, 3, 1202528963],
  [2, 3, 59, 59, 83, 4201],
  [2, 3, 1225071863],
  [2, 3, 7, 17, 19, 546859],
  [2, 3, 11, 113444977],
  [2, 3, 101, 12469423],
  [2, 3, 23, 55260841],
  [2, 3, 53, 1069, 22639],
  [2, 3, 47, 27540157],
  [2, 3, 1306188227],
  [2, 3, 7, 37, 337, 15101],
  [2, 3, 13, 43, 101, 23557],
  [2, 3, 1342020683],
  [2, 3, 1354108859],
  [2, 3, 7019, 194653],
  [2, 3, 11, 11, 281, 40543],
  [2, 3, 73, 311, 61261],
  [2, 3, 7, 200455349]
]


private def smallComposite197 (r:ℕ):Prop :=
  5∣r ∨ 7∣r ∨ 11∣r ∨ 13∣r ∨ 19∣r ∨ 29∣r ∨ 41∣r ∨ 53∣r

private instance smallCompositeDec197 (r:ℕ):Decidable (smallComposite197 r) := by
  unfold smallComposite197
  infer_instance

private def special197 (d p:ℕ):Prop :=
  (d=726 ∧ p=163337) ∨ (d=858 ∧ p=15056429) ∨
  (d=1452 ∧ p=39274031) ∨ (d=1764 ∧ p=70412231)

private instance specialDec197 (d p:ℕ):Decidable (special197 d p) := by
  unfold special197
  infer_instance

private def safeFactor194 (d t:ℕ):Prop :=
  0 < t ∧ (t ≤ 4096 ∨
    (t.Prime ∧ ((t-d)<4096 ∨ (t-d)%48≠35 ∨ ¬16∣primCarrier178 (t-d) ∨ smallComposite197 (t-d) ∨ special197 d t)))

private def certifiedRow194 (i:ℕ):Prop :=
  let d:=6*(i+1)
  let L:=factors194[i]!
  L.prod=gapCarrier194 d ∧ ∀ t∈L,safeFactor194 d t


private def safeNum195 (d t:ℕ):Prop :=
  0<t ∧ (t≤4096 ∨ ((t-d)<4096 ∨ (t-d)%48≠35 ∨ ¬16∣primCarrier178 (t-d) ∨ smallComposite197 (t-d) ∨ special197 d t))

private instance safeNumDec195 (d t:ℕ):Decidable (safeNum195 d t) := by
  unfold safeNum195
  infer_instance

private theorem makeRow195 (i:ℕ)(L:List ℕ)(hL:factors194[i]! = L)
    (hc:L.prod=gapCarrier194 (6*(i+1)) ∧ ∀ t∈L,safeNum195 (6*(i+1)) t)
    (hp:allP195 (fun t=>t≤4096 ∨ t.Prime) L):certifiedRow194 i := by
  unfold certifiedRow194
  rw[hL]
  refine ⟨hc.1,?_⟩
  intro t ht
  have hn:=hc.2 t ht
  refine ⟨hn.1,?_⟩
  rcases hn.2 with hh|hh
  · exact Or.inl hh
  · rcases allMem195 hp t ht with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h,hh⟩

set_option maxRecDepth 15000 in
private theorem row194_0 : certifiedRow194 0 := makeRow195 0 [2, 3, 47] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_1 : certifiedRow194 1 := makeRow195 1 [2, 3, 17, 19] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_2 : certifiedRow194 2 := makeRow195 2 [2, 3, 7, 149] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_3 : certifiedRow194 3 := makeRow195 3 [2, 3, 2423] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_4 : certifiedRow194 4 := makeRow195 4 [2, 3, 4679] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c4679,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_5 : certifiedRow194 5 := makeRow195 5 [2, 3, 23, 349] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_6 : certifiedRow194 6 := makeRow195 6 [2, 3, 11, 1153] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_7 : certifiedRow194 7 := makeRow195 7 [2, 3, 13, 1451] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_8 : certifiedRow194 8 := makeRow195 8 [2, 3, 26783] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c26783,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_9 : certifiedRow194 9 := makeRow195 9 [2, 3, 7, 5237] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c5237,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_10 : certifiedRow194 10 := makeRow195 10 [2, 3, 53, 919] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_11 : certifiedRow194 11 := makeRow195 11 [2, 3, 233, 271] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_12 : certifiedRow194 12 := makeRow195 12 [2, 3, 181, 443] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_13 : certifiedRow194 13 := makeRow195 13 [2, 3, 100043] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c100043,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_14 : certifiedRow194 14 := makeRow195 14 [2, 3, 122939] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c122939,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_15 : certifiedRow194 15 := makeRow195 15 [2, 3, 149087] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c149087,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_16 : certifiedRow194 16 := makeRow195 16 [2, 3, 7, 7, 7, 521] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_17 : certifiedRow194 17 := makeRow195 17 [2, 3, 11, 19273] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c19273,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_18 : certifiedRow194 18 := makeRow195 18 [2, 3, 17, 107, 137] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_19 : certifiedRow194 19 := makeRow195 19 [2, 3, 353, 823] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_20 : certifiedRow194 20 := makeRow195 20 [2, 3, 13, 19, 1361] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_21 : certifiedRow194 21 := makeRow195 21 [2, 3, 386363] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c386363,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_22 : certifiedRow194 22 := makeRow195 22 [2, 3, 173, 2551] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_23 : certifiedRow194 23 := makeRow195 23 [2, 3, 7, 101, 709] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_24 : certifiedRow194 24 := makeRow195 24 [2, 3, 29, 19531] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c19531,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_25 : certifiedRow194 25 := makeRow195 25 [2, 3, 636947] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c636947,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_26 : certifiedRow194 26 := makeRow195 26 [2, 3, 311, 2293] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_27 : certifiedRow194 27 := makeRow195 27 [2, 3, 59, 13477] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c13477,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_28 : certifiedRow194 28 := makeRow195 28 [2, 3, 11, 23, 3491] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_29 : certifiedRow194 29 := makeRow195 29 [2, 3, 101, 9679] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c9679,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_30 : certifiedRow194 30 := makeRow195 30 [2, 3, 7, 154061] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c154061,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_31 : certifiedRow194 31 := makeRow195 31 [2, 3, 43, 27581] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c27581,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_32 : certifiedRow194 32 := makeRow195 32 [2, 3, 1300463] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c1300463,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_33 : certifiedRow194 33 := makeRow195 33 [2, 3, 13, 109391] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c109391,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_34 : certifiedRow194 34 := makeRow195 34 [2, 3, 829, 1871] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_35 : certifiedRow194 35 := makeRow195 35 [2, 3, 17, 37, 2683] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_36 : certifiedRow194 36 := makeRow195 36 [2, 3, 317, 5779] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c5779,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_37 : certifiedRow194 37 := makeRow195 37 [2, 3, 7, 467, 607] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_38 : certifiedRow194 38 := makeRow195 38 [2, 3, 2144843] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c2144843,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_39 : certifiedRow194 39 := makeRow195 39 [2, 3, 11, 19, 11071] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c11071,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_40 : certifiedRow194 40 := makeRow195 40 [2, 3, 2491487] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c2491487,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_41 : certifiedRow194 41 := makeRow195 41 [2, 3, 1567, 1709] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_42 : certifiedRow194 42 := makeRow195 42 [2, 3, 641, 4483] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c4483,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_43 : certifiedRow194 43 := makeRow195 43 [2, 3, 3078503] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c3078503,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_44 : certifiedRow194 44 := makeRow195 44 [2, 3, 7, 470417] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c470417,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_45 : certifiedRow194 45 := makeRow195 45 [2, 3, 73, 48179] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c48179,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_46 : certifiedRow194 46 := makeRow195 46 [2, 3, 13, 288551] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c288551,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_47 : certifiedRow194 47 := makeRow195 47 [2, 3, 47, 85009] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c85009,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_48 : certifiedRow194 48 := makeRow195 48 [2, 3, 4250063] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c4250063,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_49 : certifiedRow194 49 := makeRow195 49 [2, 3, 4515299] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c4515299,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_50 : certifiedRow194 50 := makeRow195 50 [2, 3, 11, 435577] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c435577,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_51 : certifiedRow194 51 := makeRow195 51 [2, 3, 7, 23, 31543] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c31543,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_52 : certifiedRow194 52 := makeRow195 52 [2, 3, 17, 359, 881] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_53 : certifiedRow194 53 := makeRow195 53 [2, 3, 29, 196087] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c196087,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_54 : certifiedRow194 54 := makeRow195 54 [2, 3, 6007979] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c6007979,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_55 : certifiedRow194 55 := makeRow195 55 [2, 3, 281, 22567] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c22567,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_56 : certifiedRow194 56 := makeRow195 56 [2, 3, 6686783] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c6686783,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_57 : certifiedRow194 57 := makeRow195 57 [2, 3, 127, 55469] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c55469,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_58 : certifiedRow194 58 := makeRow195 58 [2, 3, 7, 19, 197, 283] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_59 : certifiedRow194 59 := makeRow195 59 [2, 3, 13, 599843] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c599843,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_60 : certifiedRow194 60 := makeRow195 60 [2, 3, 8194007] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c8194007,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_61 : certifiedRow194 61 := makeRow195 61 [2, 3, 11, 782113] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c782113,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_62 : certifiedRow194 62 := makeRow195 62 [2, 3, 9025883] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c9025883,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_63 : certifiedRow194 63 := makeRow195 63 [2, 3, 53, 178531] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c178531,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_64 : certifiedRow194 64 := makeRow195 64 [2, 3, 71, 139609] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c139609,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_65 : certifiedRow194 65 := makeRow195 65 [2, 3, 7, 7, 421, 503] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_66 : certifiedRow194 66 := makeRow195 66 [2, 3, 10854803] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c10854803,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_67 : certifiedRow194 67 := makeRow195 67 [2, 3, 11347703] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c11347703,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_68 : certifiedRow194 68 := makeRow195 68 [2, 3, 11855303] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c11855303,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_69 : certifiedRow194 69 := makeRow195 69 [2, 3, 17, 103, 7069] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c7069,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_70 : certifiedRow194 70 := makeRow195 70 [2, 3, 3557, 3631] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_71 : certifiedRow194 71 := makeRow195 71 [2, 3, 13468463] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c13468463,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_72 : certifiedRow194 72 := makeRow195 72 [2, 3, 7, 11, 13, 37, 379] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_73 : certifiedRow194 73 := makeRow195 73 [2, 3, 83, 176161] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c176161,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_74 : certifiedRow194 74 := makeRow195 74 [2, 3, 23, 43, 15391] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c15391,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_75 : certifiedRow194 75 := makeRow195 75 [2, 3, 107, 148021] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c148021,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_76 : certifiedRow194 76 := makeRow195 76 [2, 3, 1303, 12641] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c12641,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_77 : certifiedRow194 77 := makeRow195 77 [2, 3, 19, 901097] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c901097,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_78 : certifiedRow194 78 := makeRow195 78 [2, 3, 17787323] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c17787323,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_79 : certifiedRow194 79 := makeRow195 79 [2, 3, 7, 2638697] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c2638697,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_80 : certifiedRow194 80 := makeRow195 80 [2, 3, 19171727] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c19171727,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_81 : certifiedRow194 81 := makeRow195 81 [2, 3, 19890083] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c19890083,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_82 : certifiedRow194 82 := makeRow195 82 [2, 3, 29, 811, 877] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_83 : certifiedRow194 83 := makeRow195 83 [2, 3, 11, 1943653] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c1943653,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_84 : certifiedRow194 84 := makeRow195 84 [2, 3, 22152359] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c22152359,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_85 : certifiedRow194 85 := makeRow195 85 [2, 3, 13, 1764839] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c1764839,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_86 : certifiedRow194 86 := makeRow195 86 [2, 3, 7, 17, 17, 59, 199] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_87 : certifiedRow194 87 := makeRow195 87 [2, 3, 24579983] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c24579983,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_88 : certifiedRow194 88 := makeRow195 88 [2, 3, 353, 72031] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c72031,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_89 : certifiedRow194 89 := makeRow195 89 [2, 3, 631, 41669] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c41669,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_90 : certifiedRow194 90 := makeRow195 90 [2, 3, 2909, 9343] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c9343,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_91 : certifiedRow194 91 := makeRow195 91 [2, 3, 28084103] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c28084103,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_92 : certifiedRow194 92 := makeRow195 92 [2, 3, 2131, 13613] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c13613,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_93 : certifiedRow194 93 := makeRow195 93 [2, 3, 7, 4279229] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c4279229,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_94 : certifiedRow194 94 := makeRow195 94 [2, 3, 11, 11, 47, 5437] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c5437,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_95 : certifiedRow194 95 := makeRow195 95 [2, 3, 251, 317, 401] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_96 : certifiedRow194 96 := makeRow195 96 [2, 3, 19, 1732277] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c1732277,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_97 : certifiedRow194 97 := makeRow195 97 [2, 3, 23, 1475701] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c1475701,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_98 : certifiedRow194 98 := makeRow195 98 [2, 3, 13, 2691551] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c2691551,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_99 : certifiedRow194 99 := makeRow195 99 [2, 3, 383, 94153] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c94153,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_100 : certifiedRow194 100 := makeRow195 100 [2, 3, 7, 107, 49603] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c49603,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_101 : certifiedRow194 101 := makeRow195 101 [2, 3, 38266523] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c38266523,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_102 : certifiedRow194 102 := makeRow195 102 [2, 3, 39402443] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c39402443,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_103 : certifiedRow194 103 := makeRow195 103 [2, 3, 17, 2385919] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c2385919,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_104 : certifiedRow194 104 := makeRow195 104 [2, 3, 641, 65119] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c65119,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_105 : certifiedRow194 105 := makeRow195 105 [2, 3, 11, 3904057] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c3904057,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_106 : certifiedRow194 106 := makeRow195 106 [2, 3, 44170883] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c44170883,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_107 : certifiedRow194 107 := makeRow195 107 [2, 3, 7, 6488609] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c6488609,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_108 : certifiedRow194 108 := makeRow195 108 [2, 3, 46692983] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c46692983,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_109 : certifiedRow194 109 := makeRow195 109 [2, 3, 37, 691, 1877] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_110 : certifiedRow194 110 := makeRow195 110 [2, 3, 49309307] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c49309307,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_111 : certifiedRow194 111 := makeRow195 111 [2, 3, 13, 29, 134359] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c134359,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_112 : certifiedRow194 112 := makeRow195 112 [2, 3, 52021583] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c52021583,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_113 : certifiedRow194 113 := makeRow195 113 [2, 3, 53414243] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c53414243,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_114 : certifiedRow194 114 := makeRow195 114 [2, 3, 7, 7, 439, 2549] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_115 : certifiedRow194 115 := makeRow195 115 [2, 3, 19, 2961773] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c2961773,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_116 : certifiedRow194 116 := makeRow195 116 [2, 3, 11, 53, 99041] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c99041,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_117 : certifiedRow194 117 := makeRow195 117 [2, 3, 43, 277, 4973] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c4973,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_118 : certifiedRow194 118 := makeRow195 118 [2, 3, 73, 832211] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c832211,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_119 : certifiedRow194 119 := makeRow195 119 [2, 3, 2957, 21067] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c21067,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_120 : certifiedRow194 120 := makeRow195 120 [2, 3, 17, 23, 163337] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c163337,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_121 : certifiedRow194 121 := makeRow195 121 [2, 3, 7, 9351509] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c9351509,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_122 : certifiedRow194 122 := makeRow195 122 [2, 3, 4133, 16231] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c4133,Or.inr c16231,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_123 : certifiedRow194 123 := makeRow195 123 [2, 3, 68731463] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c68731463,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_124 : certifiedRow194 124 := makeRow195 124 [2, 3, 13, 101, 53623] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c53623,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_125 : certifiedRow194 125 := makeRow195 125 [2, 3, 107, 673921] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c673921,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_126 : certifiedRow194 126 := makeRow195 126 [2, 3, 73839323] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c73839323,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_127 : certifiedRow194 127 := makeRow195 127 [2, 3, 11, 1759, 3907] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_128 : certifiedRow194 128 := makeRow195 128 [2, 3, 7, 631, 17519] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c17519,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_129 : certifiedRow194 129 := makeRow195 129 [2, 3, 79194179] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c79194179,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_130 : certifiedRow194 130 := makeRow195 130 [2, 3, 101, 317, 2531] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_131 : certifiedRow194 131 := makeRow195 131 [2, 3, 229, 362027] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c362027,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_132 : certifiedRow194 132 := makeRow195 132 [2, 3, 84801863] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c84801863,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_133 : certifiedRow194 133 := makeRow195 133 [2, 3, 881, 98443] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c98443,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_134 : certifiedRow194 134 := makeRow195 134 [2, 3, 19, 151, 30911] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c30911,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_135 : certifiedRow194 135 := makeRow195 135 [2, 3, 7, 71, 182431] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c182431,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_136 : certifiedRow194 136 := makeRow195 136 [2, 3, 92682143] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c92682143,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_137 : certifiedRow194 137 := makeRow195 137 [2, 3, 13, 13, 17, 32971] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c32971,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_138 : certifiedRow194 138 := makeRow195 138 [2, 3, 11, 8799913] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c8799913,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_139 : certifiedRow194 139 := makeRow195 139 [2, 3, 98902439] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c98902439,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_140 : certifiedRow194 140 := makeRow195 140 [2, 3, 29, 313, 11131] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c11131,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_141 : certifiedRow194 141 := makeRow195 141 [2, 3, 47, 2195749] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c2195749,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_142 : certifiedRow194 142 := makeRow195 142 [2, 3, 7, 15056429] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c15056429,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_143 : certifiedRow194 143 := makeRow195 143 [2, 3, 23, 4679161] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c4679161,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_144 : certifiedRow194 144 := makeRow195 144 [2, 3, 1933, 56843] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c56843,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_145 : certifiedRow194 145 := makeRow195 145 [2, 3, 59, 157, 12109] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c12109,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_146 : certifiedRow194 146 := makeRow195 146 [2, 3, 37, 37, 241, 347] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_147 : certifiedRow194 147 := makeRow195 147 [2, 3, 239, 433, 1129] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_148 : certifiedRow194 148 := makeRow195 148 [2, 3, 197, 607, 997] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_149 : certifiedRow194 149 := makeRow195 149 [2, 3, 7, 11, 883, 1789] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_150 : certifiedRow194 150 := makeRow195 150 [2, 3, 13, 9544919] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c9544919,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_151 : certifiedRow194 151 := makeRow195 151 [2, 3, 149, 849427] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c849427,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_152 : certifiedRow194 152 := makeRow195 152 [2, 3, 197, 655219] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c655219,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_153 : certifiedRow194 153 := makeRow195 153 [2, 3, 19, 499, 13883] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c13883,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_154 : certifiedRow194 154 := makeRow195 154 [2, 3, 17, 7894387] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c7894387,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_155 : certifiedRow194 155 := makeRow195 155 [2, 3, 137, 307, 3253] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_156 : certifiedRow194 156 := makeRow195 156 [2, 3, 7, 83, 240043] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c240043,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_157 : certifiedRow194 157 := makeRow195 157 [2, 3, 142145963] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c142145963,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_158 : certifiedRow194 158 := makeRow195 158 [2, 3, 144861083] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c144861083,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_159 : certifiedRow194 159 := makeRow195 159 [2, 3, 147610559] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c147610559,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_160 : certifiedRow194 160 := makeRow195 160 [2, 3, 11, 43, 317959] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c317959,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_161 : certifiedRow194 161 := makeRow195 161 [2, 3, 349, 439007] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c439007,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_162 : certifiedRow194 162 := makeRow195 162 [2, 3, 156067283] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c156067283,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_163 : certifiedRow194 163 := makeRow195 163 [2, 3, 7, 7, 13, 249539] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c249539,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_164 : certifiedRow194 164 := makeRow195 164 [2, 3, 161880839] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c161880839,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_165 : certifiedRow194 165 := makeRow195 165 [2, 3, 251, 656737] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c656737,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_166 : certifiedRow194 166 := makeRow195 166 [2, 3, 23, 431, 16931] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c16931,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_167 : certifiedRow194 167 := makeRow195 167 [2, 3, 293, 583171] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c583171,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_168 : certifiedRow194 168 := makeRow195 168 [2, 3, 1951, 89153] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c89153,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_169 : certifiedRow194 169 := makeRow195 169 [2, 3, 29, 53, 229, 503] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_170 : certifiedRow194 170 := makeRow195 170 [2, 3, 7, 25740581] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c25740581,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_171 : certifiedRow194 171 := makeRow195 171 [2, 3, 11, 17, 980549] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c980549,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_172 : certifiedRow194 172 := makeRow195 172 [2, 3, 19, 103, 95339] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c95339,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_173 : certifiedRow194 173 := makeRow195 173 [2, 3, 189831563] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c189831563,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_174 : certifiedRow194 174 := makeRow195 174 [2, 3, 193122299] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c193122299,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_175 : certifiedRow194 175 := makeRow195 175 [2, 3, 196450847] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c196450847,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_176 : certifiedRow194 176 := makeRow195 176 [2, 3, 13, 15370571] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c15370571,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_177 : certifiedRow194 177 := makeRow195 177 [2, 3, 7, 29031749] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c29031749,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_178 : certifiedRow194 178 := makeRow195 178 [2, 3, 206665523] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c206665523,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_179 : certifiedRow194 179 := makeRow195 179 [2, 3, 210147479] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c210147479,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_180 : certifiedRow194 180 := makeRow195 180 [2, 3, 1607, 132961] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c132961,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_181 : certifiedRow194 181 := makeRow195 181 [2, 3, 1069, 203207] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c203207,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_182 : certifiedRow194 182 := makeRow195 182 [2, 3, 11, 107, 373, 503] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_183 : certifiedRow194 183 := makeRow195 183 [2, 3, 37, 6066659] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c6066659,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_184 : certifiedRow194 184 := makeRow195 184 [2, 3, 7, 127, 353, 727] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_185 : certifiedRow194 185 := makeRow195 185 [2, 3, 231863507] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c231863507,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_186 : certifiedRow194 186 := makeRow195 186 [2, 3, 839, 280837] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c280837,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_187 : certifiedRow194 187 := makeRow195 187 [2, 3, 6037, 39659] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c6037,Or.inr c39659,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_188 : certifiedRow194 188 := makeRow195 188 [2, 3, 17, 47, 304457] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c304457,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_189 : certifiedRow194 189 := makeRow195 189 [2, 3, 13, 23, 826561] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c826561,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_190 : certifiedRow194 190 := makeRow195 190 [2, 3, 251063387] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c251063387,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_191 : certifiedRow194 191 := makeRow195 191 [2, 3, 7, 19, 73, 26267] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c26267,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_192 : certifiedRow194 192 := makeRow195 192 [2, 3, 259030703] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c259030703,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_193 : certifiedRow194 193 := makeRow195 193 [2, 3, 11, 181, 229, 577] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_194 : certifiedRow194 194 := makeRow195 194 [2, 3, 267164819] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c267164819,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_195 : certifiedRow194 195 := makeRow195 195 [2, 3, 173, 1568179] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c1568179,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_196 : certifiedRow194 196 := makeRow195 196 [2, 3, 211, 1305533] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c1305533,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_197 : certifiedRow194 197 := makeRow195 197 [2, 3, 251, 1114273] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c1114273,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_198 : certifiedRow194 198 := makeRow195 198 [2, 3, 7, 29, 1398721] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c1398721,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_199 : certifiedRow194 199 := makeRow195 199 [2, 3, 4447, 64817] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c4447,Or.inr c64817,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_200 : certifiedRow194 200 := makeRow195 200 [2, 3, 292585247] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c292585247,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_201 : certifiedRow194 201 := makeRow195 201 [2, 3, 6829, 43487] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c6829,Or.inr c43487,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_202 : certifiedRow194 202 := makeRow195 202 [2, 3, 13, 23184911] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c23184911,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_203 : certifiedRow194 203 := makeRow195 203 [2, 3, 43, 7113461] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c7113461,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_204 : certifiedRow194 204 := makeRow195 204 [2, 3, 11, 59, 478271] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c478271,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_205 : certifiedRow194 205 := makeRow195 205 [2, 3, 7, 17, 2646733] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c2646733,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_206 : certifiedRow194 206 := makeRow195 206 [2, 3, 71, 277, 16249] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c16249,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_207 : certifiedRow194 207 := makeRow195 207 [2, 3, 107, 1031, 2939] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_208 : certifiedRow194 208 := makeRow195 208 [2, 3, 328919183] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c328919183,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_209 : certifiedRow194 209 := makeRow195 209 [2, 3, 883, 377873] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c377873,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_210 : certifiedRow194 210 := makeRow195 210 [2, 3, 19, 2579, 6907] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c6907,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_211 : certifiedRow194 211 := makeRow195 211 [2, 3, 269, 1276147] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c1276147,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_212 : certifiedRow194 212 := makeRow195 212 [2, 3, 7, 7, 23, 308929] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c308929,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_213 : certifiedRow194 213 := makeRow195 213 [2, 3, 353088443] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c353088443,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_214 : certifiedRow194 214 := makeRow195 214 [2, 3, 358060139] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c358060139,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_215 : certifiedRow194 215 := makeRow195 215 [2, 3, 11, 11, 13, 230819] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c230819,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_216 : certifiedRow194 216 := makeRow195 216 [2, 3, 5813, 63331] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c5813,Or.inr c63331,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_217 : certifiedRow194 217 := makeRow195 217 [2, 3, 373254803] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c373254803,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_218 : certifiedRow194 218 := makeRow195 218 [2, 3, 378413603] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c378413603,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_219 : certifiedRow194 219 := makeRow195 219 [2, 3, 7, 54802817] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c54802817,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_220 : certifiedRow194 220 := makeRow195 220 [2, 3, 37, 10510091] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c10510091,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_221 : certifiedRow194 221 := makeRow195 221 [2, 3, 4649, 84787] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c4649,Or.inr c84787,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_222 : certifiedRow194 222 := makeRow195 222 [2, 3, 17, 53, 443423] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c443423,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_223 : certifiedRow194 223 := makeRow195 223 [2, 3, 404921663] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c404921663,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_224 : certifiedRow194 224 := makeRow195 224 [2, 3, 431, 952129] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c952129,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_225 : certifiedRow194 225 := makeRow195 225 [2, 3, 101, 811, 5077] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c5077,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_226 : certifiedRow194 226 := makeRow195 226 [2, 3, 7, 11, 5472799] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c5472799,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_227 : certifiedRow194 227 := makeRow195 227 [2, 3, 29, 14724067] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c14724067,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_228 : certifiedRow194 228 := makeRow195 228 [2, 3, 13, 33279971] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c33279971,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_229 : certifiedRow194 229 := makeRow195 229 [2, 3, 19, 23070041] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c23070041,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_230 : certifiedRow194 230 := makeRow195 230 [2, 3, 16477, 26951] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c16477,Or.inr c26951,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_231 : certifiedRow194 231 := makeRow195 231 [2, 3, 101, 4454083] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c4454083,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_232 : certifiedRow194 232 := makeRow195 232 [2, 3, 107, 4258909] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c4258909,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_233 : certifiedRow194 233 := makeRow195 233 [2, 3, 7, 6491, 10159] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c6491,Or.inr c10159,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_234 : certifiedRow194 234 := makeRow195 234 [2, 3, 467536259] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c467536259,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_235 : certifiedRow194 235 := makeRow195 235 [2, 3, 23, 47, 438047] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c438047,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_236 : certifiedRow194 236 := makeRow195 236 [2, 3, 479572343] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c479572343,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_237 : certifiedRow194 237 := makeRow195 237 [2, 3, 11, 4649, 9497] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c4649,Or.inr c9497,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_238 : certifiedRow194 238 := makeRow195 238 [2, 3, 349, 1409207] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c1409207,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_239 : certifiedRow194 239 := makeRow195 239 [2, 3, 17, 83, 352949] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c352949,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_240 : certifiedRow194 240 := makeRow195 240 [2, 3, 7, 311, 231631] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c231631,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_241 : certifiedRow194 241 := makeRow195 241 [2, 3, 13, 39274031] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c39274031,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_242 : certifiedRow194 242 := makeRow195 242 [2, 3, 516916403] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c516916403,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_243 : certifiedRow194 243 := makeRow195 243 [2, 3, 2803, 186701] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c186701,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_244 : certifiedRow194 244 := makeRow195 244 [2, 3, 233, 2273743] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c2273743,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_245 : certifiedRow194 245 := makeRow195 245 [2, 3, 536294267] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c536294267,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_246 : certifiedRow194 246 := makeRow195 246 [2, 3, 43, 12624641] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c12624641,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_247 : certifiedRow194 247 := makeRow195 247 [2, 3, 7, 78496889] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c78496889,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_248 : certifiedRow194 248 := makeRow195 248 [2, 3, 11, 19, 19, 140053] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c140053,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_249 : certifiedRow194 249 := makeRow195 249 [2, 3, 12487, 45077] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c12487,Or.inr c45077,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_250 : certifiedRow194 250 := makeRow195 250 [2, 3, 797, 714751] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c714751,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_251 : certifiedRow194 251 := makeRow195 251 [2, 3, 12227, 47149] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c12227,Or.inr c47149,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_252 : certifiedRow194 252 := makeRow195 252 [2, 3, 583379543] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c583379543,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_253 : certifiedRow194 253 := makeRow195 253 [2, 3, 7573, 77951] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c7573,Or.inr c77951,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_254 : certifiedRow194 254 := makeRow195 254 [2, 3, 7, 13, 401, 16369] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c16369,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_255 : certifiedRow194 255 := makeRow195 255 [2, 3, 197, 3067891] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c3067891,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_256 : certifiedRow194 256 := makeRow195 256 [2, 3, 17, 29, 587, 2113] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_257 : certifiedRow194 257 := makeRow195 257 [2, 3, 37, 16720199] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c16720199,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_258 : certifiedRow194 258 := makeRow195 258 [2, 3, 23, 27211621] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c27211621,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_259 : certifiedRow194 259 := makeRow195 259 [2, 3, 11, 57558469] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c57558469,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_260 : certifiedRow194 260 := makeRow195 260 [2, 3, 640475207] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c640475207,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_261 : certifiedRow194 261 := makeRow195 261 [2, 3, 7, 7, 2593, 5099] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c5099,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_262 : certifiedRow194 262 := makeRow195 262 [2, 3, 619, 1058657] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c1058657,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_263 : certifiedRow194 263 := makeRow195 263 [2, 3, 59, 11234077] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c11234077,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_264 : certifiedRow194 264 := makeRow195 264 [2, 3, 73, 9183143] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c9183143,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_265 : certifiedRow194 265 := makeRow195 265 [2, 3, 587, 1155001] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c1155001,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_266 : certifiedRow194 266 := makeRow195 266 [2, 3, 2713, 252731] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c252731,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_267 : certifiedRow194 267 := makeRow195 267 [2, 3, 13, 19, 541, 5189] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c5189,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_268 : certifiedRow194 268 := makeRow195 268 [2, 3, 7, 100168529] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c100168529,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_269 : certifiedRow194 269 := makeRow195 269 [2, 3, 709027019] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c709027019,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_270 : certifiedRow194 270 := makeRow195 270 [2, 3, 11, 487, 133831] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c133831,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_271 : certifiedRow194 271 := makeRow195 271 [2, 3, 724896863] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c724896863,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_272 : certifiedRow194 272 := makeRow195 272 [2, 3, 732919823] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c732919823,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_273 : certifiedRow194 273 := makeRow195 273 [2, 3, 17, 4243, 10273] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c4243,Or.inr c10273,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_274 : certifiedRow194 274 := makeRow195 274 [2, 3, 277, 809, 3343] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_275 : certifiedRow194 275 := makeRow195 275 [2, 3, 7, 53, 103, 19819] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c19819,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_276 : certifiedRow194 276 := makeRow195 276 [2, 3, 765603623] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c765603623,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_277 : certifiedRow194 277 := makeRow195 277 [2, 3, 71, 569, 19157] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c19157,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_278 : certifiedRow194 278 := makeRow195 278 [2, 3, 4337, 180379] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c4337,Or.inr c180379,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_279 : certifiedRow194 279 := makeRow195 279 [2, 3, 23041, 34319] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c23041,Or.inr c34319,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_280 : certifiedRow194 280 := makeRow195 280 [2, 3, 13, 61480379] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c61480379,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_281 : certifiedRow194 281 := makeRow195 281 [2, 3, 11, 23, 1583, 2017] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_282 : certifiedRow194 282 := makeRow195 282 [2, 3, 7, 47, 271, 9157] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c9157,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_283 : certifiedRow194 283 := makeRow195 283 [2, 3, 23917, 34499] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c23917,Or.inr c34499,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_284 : certifiedRow194 284 := makeRow195 284 [2, 3, 833857559] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c833857559,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_285 : certifiedRow194 285 := makeRow195 285 [2, 3, 29, 151, 199, 967] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_286 : certifiedRow194 286 := makeRow195 286 [2, 3, 19, 419, 106963] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c106963,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_287 : certifiedRow194 287 := makeRow195 287 [2, 3, 860462783] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c860462783,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_288 : certifiedRow194 288 := makeRow195 288 [2, 3, 869455343] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c869455343,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_289 : certifiedRow194 289 := makeRow195 289 [2, 3, 7, 43, 107, 27277] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c27277,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_290 : certifiedRow194 290 := makeRow195 290 [2, 3, 17, 52213411] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c52213411,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_291 : certifiedRow194 291 := makeRow195 291 [2, 3, 1213, 739331] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c739331,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_292 : certifiedRow194 292 := makeRow195 292 [2, 3, 11, 137, 727, 827] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_293 : certifiedRow194 293 := makeRow195 293 [2, 3, 13, 70412231] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c70412231,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_294 : certifiedRow194 294 := makeRow195 294 [2, 3, 37, 449, 55663] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c55663,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_295 : certifiedRow194 295 := makeRow195 295 [2, 3, 18401, 50767] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c18401,Or.inr c50767,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_296 : certifiedRow194 296 := makeRow195 296 [2, 3, 7, 3469, 38861] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c38861,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_297 : certifiedRow194 297 := makeRow195 297 [2, 3, 953223923] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c953223923,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_298 : certifiedRow194 298 := makeRow195 298 [2, 3, 962850563] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c962850563,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_299 : certifiedRow194 299 := makeRow195 299 [2, 3, 1051, 925349] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c925349,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_300 : certifiedRow194 300 := makeRow195 300 [2, 3, 149, 6592603] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c6592603,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_301 : certifiedRow194 301 := makeRow195 301 [2, 3, 311, 3190093] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c3190093,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_302 : certifiedRow194 302 := makeRow195 302 [2, 3, 157, 6382199] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c6382199,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_303 : certifiedRow194 303 := makeRow195 303 [2, 3, 7, 11, 13142299] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c13142299,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_304 : certifiedRow194 304 := makeRow195 304 [2, 3, 23, 44433673] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c44433673,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_305 : certifiedRow194 305 := makeRow195 305 [2, 3, 19, 1051, 51683] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c51683,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_306 : certifiedRow194 306 := makeRow195 306 [2, 3, 13, 13, 6166907] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c6166907,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_307 : certifiedRow194 307 := makeRow195 307 [2, 3, 17, 1553, 39863] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c39863,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_308 : certifiedRow194 308 := makeRow195 308 [2, 3, 10657, 99719] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c10657,Or.inr c99719,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_309 : certifiedRow194 309 := makeRow195 309 [2, 3, 887, 1209757] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c1209757,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_310 : certifiedRow194 310 := makeRow195 310 [2, 3, 7, 7, 701, 31543] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c31543,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_311 : certifiedRow194 311 := makeRow195 311 [2, 3, 127, 8613809] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c8613809,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_312 : certifiedRow194 312 := makeRow195 312 [2, 3, 1104504383] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c1104504383,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_313 : certifiedRow194 313 := makeRow195 313 [2, 3, 1567, 711629] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c711629,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_314 : certifiedRow194 314 := makeRow195 314 [2, 3, 11, 29, 107, 32983] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c32983,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_315 : certifiedRow194 315 := makeRow195 315 [2, 3, 1136562887] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c1136562887,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_316 : certifiedRow194 316 := makeRow195 316 [2, 3, 1147385303] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c1147385303,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_317 : certifiedRow194 317 := makeRow195 317 [2, 3, 7, 4013, 41233] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c41233,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_318 : certifiedRow194 318 := makeRow195 318 [2, 3, 1169235803] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c1169235803,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_319 : certifiedRow194 319 := makeRow195 319 [2, 3, 13, 90789563] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c90789563,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_320 : certifiedRow194 320 := makeRow195 320 [2, 3, 1191361967] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c1191361967,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_321 : certifiedRow194 321 := makeRow195 321 [2, 3, 1202528963] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c1202528963,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_322 : certifiedRow194 322 := makeRow195 322 [2, 3, 59, 59, 83, 4201] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c4201,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_323 : certifiedRow194 323 := makeRow195 323 [2, 3, 1225071863] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c1225071863,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_324 : certifiedRow194 324 := makeRow195 324 [2, 3, 7, 17, 19, 546859] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c546859,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_325 : certifiedRow194 325 := makeRow195 325 [2, 3, 11, 113444977] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c113444977,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_326 : certifiedRow194 326 := makeRow195 326 [2, 3, 101, 12469423] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c12469423,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_327 : certifiedRow194 327 := makeRow195 327 [2, 3, 23, 55260841] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c55260841,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_328 : certifiedRow194 328 := makeRow195 328 [2, 3, 53, 1069, 22639] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c22639,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_329 : certifiedRow194 329 := makeRow195 329 [2, 3, 47, 27540157] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c27540157,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_330 : certifiedRow194 330 := makeRow195 330 [2, 3, 1306188227] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c1306188227,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_331 : certifiedRow194 331 := makeRow195 331 [2, 3, 7, 37, 337, 15101] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c15101,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_332 : certifiedRow194 332 := makeRow195 332 [2, 3, 13, 43, 101, 23557] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c23557,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_333 : certifiedRow194 333 := makeRow195 333 [2, 3, 1342020683] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c1342020683,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_334 : certifiedRow194 334 := makeRow195 334 [2, 3, 1354108859] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c1354108859,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_335 : certifiedRow194 335 := makeRow195 335 [2, 3, 7019, 194653] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inr c7019,Or.inr c194653,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_336 : certifiedRow194 336 := makeRow195 336 [2, 3, 11, 11, 281, 40543] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c40543,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_337 : certifiedRow194 337 := makeRow195 337 [2, 3, 73, 311, 61261] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c61261,True.intro⟩
set_option maxRecDepth 15000 in
private theorem row194_338 : certifiedRow194 338 := makeRow195 338 [2, 3, 7, 200455349] (by rfl) (by decide +kernel) ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inr c200455349,True.intro⟩
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_0 : ∀ i:Fin 6, certifiedRow194 (i.val+0) := by
  intro i
  fin_cases i
  · exact row194_0
  · exact row194_1
  · exact row194_2
  · exact row194_3
  · exact row194_4
  · exact row194_5
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_6 : ∀ i:Fin 6, certifiedRow194 (i.val+6) := by
  intro i
  fin_cases i
  · exact row194_6
  · exact row194_7
  · exact row194_8
  · exact row194_9
  · exact row194_10
  · exact row194_11
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_12 : ∀ i:Fin 6, certifiedRow194 (i.val+12) := by
  intro i
  fin_cases i
  · exact row194_12
  · exact row194_13
  · exact row194_14
  · exact row194_15
  · exact row194_16
  · exact row194_17
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_18 : ∀ i:Fin 6, certifiedRow194 (i.val+18) := by
  intro i
  fin_cases i
  · exact row194_18
  · exact row194_19
  · exact row194_20
  · exact row194_21
  · exact row194_22
  · exact row194_23
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_24 : ∀ i:Fin 6, certifiedRow194 (i.val+24) := by
  intro i
  fin_cases i
  · exact row194_24
  · exact row194_25
  · exact row194_26
  · exact row194_27
  · exact row194_28
  · exact row194_29
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_30 : ∀ i:Fin 6, certifiedRow194 (i.val+30) := by
  intro i
  fin_cases i
  · exact row194_30
  · exact row194_31
  · exact row194_32
  · exact row194_33
  · exact row194_34
  · exact row194_35
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_36 : ∀ i:Fin 6, certifiedRow194 (i.val+36) := by
  intro i
  fin_cases i
  · exact row194_36
  · exact row194_37
  · exact row194_38
  · exact row194_39
  · exact row194_40
  · exact row194_41
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_42 : ∀ i:Fin 6, certifiedRow194 (i.val+42) := by
  intro i
  fin_cases i
  · exact row194_42
  · exact row194_43
  · exact row194_44
  · exact row194_45
  · exact row194_46
  · exact row194_47
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_48 : ∀ i:Fin 6, certifiedRow194 (i.val+48) := by
  intro i
  fin_cases i
  · exact row194_48
  · exact row194_49
  · exact row194_50
  · exact row194_51
  · exact row194_52
  · exact row194_53
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_54 : ∀ i:Fin 6, certifiedRow194 (i.val+54) := by
  intro i
  fin_cases i
  · exact row194_54
  · exact row194_55
  · exact row194_56
  · exact row194_57
  · exact row194_58
  · exact row194_59
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_60 : ∀ i:Fin 6, certifiedRow194 (i.val+60) := by
  intro i
  fin_cases i
  · exact row194_60
  · exact row194_61
  · exact row194_62
  · exact row194_63
  · exact row194_64
  · exact row194_65
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_66 : ∀ i:Fin 6, certifiedRow194 (i.val+66) := by
  intro i
  fin_cases i
  · exact row194_66
  · exact row194_67
  · exact row194_68
  · exact row194_69
  · exact row194_70
  · exact row194_71
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_72 : ∀ i:Fin 6, certifiedRow194 (i.val+72) := by
  intro i
  fin_cases i
  · exact row194_72
  · exact row194_73
  · exact row194_74
  · exact row194_75
  · exact row194_76
  · exact row194_77
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_78 : ∀ i:Fin 6, certifiedRow194 (i.val+78) := by
  intro i
  fin_cases i
  · exact row194_78
  · exact row194_79
  · exact row194_80
  · exact row194_81
  · exact row194_82
  · exact row194_83
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_84 : ∀ i:Fin 6, certifiedRow194 (i.val+84) := by
  intro i
  fin_cases i
  · exact row194_84
  · exact row194_85
  · exact row194_86
  · exact row194_87
  · exact row194_88
  · exact row194_89
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_90 : ∀ i:Fin 6, certifiedRow194 (i.val+90) := by
  intro i
  fin_cases i
  · exact row194_90
  · exact row194_91
  · exact row194_92
  · exact row194_93
  · exact row194_94
  · exact row194_95
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_96 : ∀ i:Fin 6, certifiedRow194 (i.val+96) := by
  intro i
  fin_cases i
  · exact row194_96
  · exact row194_97
  · exact row194_98
  · exact row194_99
  · exact row194_100
  · exact row194_101
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_102 : ∀ i:Fin 6, certifiedRow194 (i.val+102) := by
  intro i
  fin_cases i
  · exact row194_102
  · exact row194_103
  · exact row194_104
  · exact row194_105
  · exact row194_106
  · exact row194_107
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_108 : ∀ i:Fin 6, certifiedRow194 (i.val+108) := by
  intro i
  fin_cases i
  · exact row194_108
  · exact row194_109
  · exact row194_110
  · exact row194_111
  · exact row194_112
  · exact row194_113
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_114 : ∀ i:Fin 6, certifiedRow194 (i.val+114) := by
  intro i
  fin_cases i
  · exact row194_114
  · exact row194_115
  · exact row194_116
  · exact row194_117
  · exact row194_118
  · exact row194_119
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_120 : ∀ i:Fin 6, certifiedRow194 (i.val+120) := by
  intro i
  fin_cases i
  · exact row194_120
  · exact row194_121
  · exact row194_122
  · exact row194_123
  · exact row194_124
  · exact row194_125
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_126 : ∀ i:Fin 6, certifiedRow194 (i.val+126) := by
  intro i
  fin_cases i
  · exact row194_126
  · exact row194_127
  · exact row194_128
  · exact row194_129
  · exact row194_130
  · exact row194_131
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_132 : ∀ i:Fin 6, certifiedRow194 (i.val+132) := by
  intro i
  fin_cases i
  · exact row194_132
  · exact row194_133
  · exact row194_134
  · exact row194_135
  · exact row194_136
  · exact row194_137
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_138 : ∀ i:Fin 6, certifiedRow194 (i.val+138) := by
  intro i
  fin_cases i
  · exact row194_138
  · exact row194_139
  · exact row194_140
  · exact row194_141
  · exact row194_142
  · exact row194_143
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_144 : ∀ i:Fin 6, certifiedRow194 (i.val+144) := by
  intro i
  fin_cases i
  · exact row194_144
  · exact row194_145
  · exact row194_146
  · exact row194_147
  · exact row194_148
  · exact row194_149
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_150 : ∀ i:Fin 6, certifiedRow194 (i.val+150) := by
  intro i
  fin_cases i
  · exact row194_150
  · exact row194_151
  · exact row194_152
  · exact row194_153
  · exact row194_154
  · exact row194_155
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_156 : ∀ i:Fin 6, certifiedRow194 (i.val+156) := by
  intro i
  fin_cases i
  · exact row194_156
  · exact row194_157
  · exact row194_158
  · exact row194_159
  · exact row194_160
  · exact row194_161
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_162 : ∀ i:Fin 6, certifiedRow194 (i.val+162) := by
  intro i
  fin_cases i
  · exact row194_162
  · exact row194_163
  · exact row194_164
  · exact row194_165
  · exact row194_166
  · exact row194_167
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_168 : ∀ i:Fin 6, certifiedRow194 (i.val+168) := by
  intro i
  fin_cases i
  · exact row194_168
  · exact row194_169
  · exact row194_170
  · exact row194_171
  · exact row194_172
  · exact row194_173
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_174 : ∀ i:Fin 6, certifiedRow194 (i.val+174) := by
  intro i
  fin_cases i
  · exact row194_174
  · exact row194_175
  · exact row194_176
  · exact row194_177
  · exact row194_178
  · exact row194_179
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_180 : ∀ i:Fin 6, certifiedRow194 (i.val+180) := by
  intro i
  fin_cases i
  · exact row194_180
  · exact row194_181
  · exact row194_182
  · exact row194_183
  · exact row194_184
  · exact row194_185
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_186 : ∀ i:Fin 6, certifiedRow194 (i.val+186) := by
  intro i
  fin_cases i
  · exact row194_186
  · exact row194_187
  · exact row194_188
  · exact row194_189
  · exact row194_190
  · exact row194_191
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_192 : ∀ i:Fin 6, certifiedRow194 (i.val+192) := by
  intro i
  fin_cases i
  · exact row194_192
  · exact row194_193
  · exact row194_194
  · exact row194_195
  · exact row194_196
  · exact row194_197
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_198 : ∀ i:Fin 6, certifiedRow194 (i.val+198) := by
  intro i
  fin_cases i
  · exact row194_198
  · exact row194_199
  · exact row194_200
  · exact row194_201
  · exact row194_202
  · exact row194_203
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_204 : ∀ i:Fin 6, certifiedRow194 (i.val+204) := by
  intro i
  fin_cases i
  · exact row194_204
  · exact row194_205
  · exact row194_206
  · exact row194_207
  · exact row194_208
  · exact row194_209
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_210 : ∀ i:Fin 6, certifiedRow194 (i.val+210) := by
  intro i
  fin_cases i
  · exact row194_210
  · exact row194_211
  · exact row194_212
  · exact row194_213
  · exact row194_214
  · exact row194_215
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_216 : ∀ i:Fin 6, certifiedRow194 (i.val+216) := by
  intro i
  fin_cases i
  · exact row194_216
  · exact row194_217
  · exact row194_218
  · exact row194_219
  · exact row194_220
  · exact row194_221
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_222 : ∀ i:Fin 6, certifiedRow194 (i.val+222) := by
  intro i
  fin_cases i
  · exact row194_222
  · exact row194_223
  · exact row194_224
  · exact row194_225
  · exact row194_226
  · exact row194_227
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_228 : ∀ i:Fin 6, certifiedRow194 (i.val+228) := by
  intro i
  fin_cases i
  · exact row194_228
  · exact row194_229
  · exact row194_230
  · exact row194_231
  · exact row194_232
  · exact row194_233
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_234 : ∀ i:Fin 6, certifiedRow194 (i.val+234) := by
  intro i
  fin_cases i
  · exact row194_234
  · exact row194_235
  · exact row194_236
  · exact row194_237
  · exact row194_238
  · exact row194_239
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_240 : ∀ i:Fin 6, certifiedRow194 (i.val+240) := by
  intro i
  fin_cases i
  · exact row194_240
  · exact row194_241
  · exact row194_242
  · exact row194_243
  · exact row194_244
  · exact row194_245
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_246 : ∀ i:Fin 6, certifiedRow194 (i.val+246) := by
  intro i
  fin_cases i
  · exact row194_246
  · exact row194_247
  · exact row194_248
  · exact row194_249
  · exact row194_250
  · exact row194_251
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_252 : ∀ i:Fin 6, certifiedRow194 (i.val+252) := by
  intro i
  fin_cases i
  · exact row194_252
  · exact row194_253
  · exact row194_254
  · exact row194_255
  · exact row194_256
  · exact row194_257
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_258 : ∀ i:Fin 6, certifiedRow194 (i.val+258) := by
  intro i
  fin_cases i
  · exact row194_258
  · exact row194_259
  · exact row194_260
  · exact row194_261
  · exact row194_262
  · exact row194_263
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_264 : ∀ i:Fin 6, certifiedRow194 (i.val+264) := by
  intro i
  fin_cases i
  · exact row194_264
  · exact row194_265
  · exact row194_266
  · exact row194_267
  · exact row194_268
  · exact row194_269
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_270 : ∀ i:Fin 6, certifiedRow194 (i.val+270) := by
  intro i
  fin_cases i
  · exact row194_270
  · exact row194_271
  · exact row194_272
  · exact row194_273
  · exact row194_274
  · exact row194_275
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_276 : ∀ i:Fin 6, certifiedRow194 (i.val+276) := by
  intro i
  fin_cases i
  · exact row194_276
  · exact row194_277
  · exact row194_278
  · exact row194_279
  · exact row194_280
  · exact row194_281
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_282 : ∀ i:Fin 6, certifiedRow194 (i.val+282) := by
  intro i
  fin_cases i
  · exact row194_282
  · exact row194_283
  · exact row194_284
  · exact row194_285
  · exact row194_286
  · exact row194_287
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_288 : ∀ i:Fin 6, certifiedRow194 (i.val+288) := by
  intro i
  fin_cases i
  · exact row194_288
  · exact row194_289
  · exact row194_290
  · exact row194_291
  · exact row194_292
  · exact row194_293
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_294 : ∀ i:Fin 6, certifiedRow194 (i.val+294) := by
  intro i
  fin_cases i
  · exact row194_294
  · exact row194_295
  · exact row194_296
  · exact row194_297
  · exact row194_298
  · exact row194_299
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_300 : ∀ i:Fin 6, certifiedRow194 (i.val+300) := by
  intro i
  fin_cases i
  · exact row194_300
  · exact row194_301
  · exact row194_302
  · exact row194_303
  · exact row194_304
  · exact row194_305
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_306 : ∀ i:Fin 6, certifiedRow194 (i.val+306) := by
  intro i
  fin_cases i
  · exact row194_306
  · exact row194_307
  · exact row194_308
  · exact row194_309
  · exact row194_310
  · exact row194_311
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_312 : ∀ i:Fin 6, certifiedRow194 (i.val+312) := by
  intro i
  fin_cases i
  · exact row194_312
  · exact row194_313
  · exact row194_314
  · exact row194_315
  · exact row194_316
  · exact row194_317
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_318 : ∀ i:Fin 6, certifiedRow194 (i.val+318) := by
  intro i
  fin_cases i
  · exact row194_318
  · exact row194_319
  · exact row194_320
  · exact row194_321
  · exact row194_322
  · exact row194_323
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_324 : ∀ i:Fin 6, certifiedRow194 (i.val+324) := by
  intro i
  fin_cases i
  · exact row194_324
  · exact row194_325
  · exact row194_326
  · exact row194_327
  · exact row194_328
  · exact row194_329
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_330 : ∀ i:Fin 6, certifiedRow194 (i.val+330) := by
  intro i
  fin_cases i
  · exact row194_330
  · exact row194_331
  · exact row194_332
  · exact row194_333
  · exact row194_334
  · exact row194_335
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRow194_336 : ∀ i:Fin 3, certifiedRow194 (i.val+336) := by
  intro i
  fin_cases i
  · exact row194_336
  · exact row194_337
  · exact row194_338
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem checkedRows194 (i:ℕ)(hi:i<339): certifiedRow194 i := by
  by_cases H0 : i < 6
  · have H:=checkedRow194_0 ⟨i-0,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-0)+0=i by omega)) H
  by_cases H6 : i < 12
  · have H:=checkedRow194_6 ⟨i-6,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-6)+6=i by omega)) H
  by_cases H12 : i < 18
  · have H:=checkedRow194_12 ⟨i-12,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-12)+12=i by omega)) H
  by_cases H18 : i < 24
  · have H:=checkedRow194_18 ⟨i-18,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-18)+18=i by omega)) H
  by_cases H24 : i < 30
  · have H:=checkedRow194_24 ⟨i-24,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-24)+24=i by omega)) H
  by_cases H30 : i < 36
  · have H:=checkedRow194_30 ⟨i-30,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-30)+30=i by omega)) H
  by_cases H36 : i < 42
  · have H:=checkedRow194_36 ⟨i-36,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-36)+36=i by omega)) H
  by_cases H42 : i < 48
  · have H:=checkedRow194_42 ⟨i-42,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-42)+42=i by omega)) H
  by_cases H48 : i < 54
  · have H:=checkedRow194_48 ⟨i-48,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-48)+48=i by omega)) H
  by_cases H54 : i < 60
  · have H:=checkedRow194_54 ⟨i-54,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-54)+54=i by omega)) H
  by_cases H60 : i < 66
  · have H:=checkedRow194_60 ⟨i-60,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-60)+60=i by omega)) H
  by_cases H66 : i < 72
  · have H:=checkedRow194_66 ⟨i-66,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-66)+66=i by omega)) H
  by_cases H72 : i < 78
  · have H:=checkedRow194_72 ⟨i-72,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-72)+72=i by omega)) H
  by_cases H78 : i < 84
  · have H:=checkedRow194_78 ⟨i-78,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-78)+78=i by omega)) H
  by_cases H84 : i < 90
  · have H:=checkedRow194_84 ⟨i-84,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-84)+84=i by omega)) H
  by_cases H90 : i < 96
  · have H:=checkedRow194_90 ⟨i-90,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-90)+90=i by omega)) H
  by_cases H96 : i < 102
  · have H:=checkedRow194_96 ⟨i-96,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-96)+96=i by omega)) H
  by_cases H102 : i < 108
  · have H:=checkedRow194_102 ⟨i-102,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-102)+102=i by omega)) H
  by_cases H108 : i < 114
  · have H:=checkedRow194_108 ⟨i-108,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-108)+108=i by omega)) H
  by_cases H114 : i < 120
  · have H:=checkedRow194_114 ⟨i-114,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-114)+114=i by omega)) H
  by_cases H120 : i < 126
  · have H:=checkedRow194_120 ⟨i-120,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-120)+120=i by omega)) H
  by_cases H126 : i < 132
  · have H:=checkedRow194_126 ⟨i-126,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-126)+126=i by omega)) H
  by_cases H132 : i < 138
  · have H:=checkedRow194_132 ⟨i-132,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-132)+132=i by omega)) H
  by_cases H138 : i < 144
  · have H:=checkedRow194_138 ⟨i-138,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-138)+138=i by omega)) H
  by_cases H144 : i < 150
  · have H:=checkedRow194_144 ⟨i-144,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-144)+144=i by omega)) H
  by_cases H150 : i < 156
  · have H:=checkedRow194_150 ⟨i-150,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-150)+150=i by omega)) H
  by_cases H156 : i < 162
  · have H:=checkedRow194_156 ⟨i-156,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-156)+156=i by omega)) H
  by_cases H162 : i < 168
  · have H:=checkedRow194_162 ⟨i-162,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-162)+162=i by omega)) H
  by_cases H168 : i < 174
  · have H:=checkedRow194_168 ⟨i-168,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-168)+168=i by omega)) H
  by_cases H174 : i < 180
  · have H:=checkedRow194_174 ⟨i-174,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-174)+174=i by omega)) H
  by_cases H180 : i < 186
  · have H:=checkedRow194_180 ⟨i-180,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-180)+180=i by omega)) H
  by_cases H186 : i < 192
  · have H:=checkedRow194_186 ⟨i-186,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-186)+186=i by omega)) H
  by_cases H192 : i < 198
  · have H:=checkedRow194_192 ⟨i-192,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-192)+192=i by omega)) H
  by_cases H198 : i < 204
  · have H:=checkedRow194_198 ⟨i-198,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-198)+198=i by omega)) H
  by_cases H204 : i < 210
  · have H:=checkedRow194_204 ⟨i-204,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-204)+204=i by omega)) H
  by_cases H210 : i < 216
  · have H:=checkedRow194_210 ⟨i-210,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-210)+210=i by omega)) H
  by_cases H216 : i < 222
  · have H:=checkedRow194_216 ⟨i-216,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-216)+216=i by omega)) H
  by_cases H222 : i < 228
  · have H:=checkedRow194_222 ⟨i-222,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-222)+222=i by omega)) H
  by_cases H228 : i < 234
  · have H:=checkedRow194_228 ⟨i-228,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-228)+228=i by omega)) H
  by_cases H234 : i < 240
  · have H:=checkedRow194_234 ⟨i-234,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-234)+234=i by omega)) H
  by_cases H240 : i < 246
  · have H:=checkedRow194_240 ⟨i-240,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-240)+240=i by omega)) H
  by_cases H246 : i < 252
  · have H:=checkedRow194_246 ⟨i-246,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-246)+246=i by omega)) H
  by_cases H252 : i < 258
  · have H:=checkedRow194_252 ⟨i-252,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-252)+252=i by omega)) H
  by_cases H258 : i < 264
  · have H:=checkedRow194_258 ⟨i-258,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-258)+258=i by omega)) H
  by_cases H264 : i < 270
  · have H:=checkedRow194_264 ⟨i-264,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-264)+264=i by omega)) H
  by_cases H270 : i < 276
  · have H:=checkedRow194_270 ⟨i-270,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-270)+270=i by omega)) H
  by_cases H276 : i < 282
  · have H:=checkedRow194_276 ⟨i-276,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-276)+276=i by omega)) H
  by_cases H282 : i < 288
  · have H:=checkedRow194_282 ⟨i-282,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-282)+282=i by omega)) H
  by_cases H288 : i < 294
  · have H:=checkedRow194_288 ⟨i-288,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-288)+288=i by omega)) H
  by_cases H294 : i < 300
  · have H:=checkedRow194_294 ⟨i-294,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-294)+294=i by omega)) H
  by_cases H300 : i < 306
  · have H:=checkedRow194_300 ⟨i-300,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-300)+300=i by omega)) H
  by_cases H306 : i < 312
  · have H:=checkedRow194_306 ⟨i-306,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-306)+306=i by omega)) H
  by_cases H312 : i < 318
  · have H:=checkedRow194_312 ⟨i-312,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-312)+312=i by omega)) H
  by_cases H318 : i < 324
  · have H:=checkedRow194_318 ⟨i-318,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-318)+318=i by omega)) H
  by_cases H324 : i < 330
  · have H:=checkedRow194_324 ⟨i-324,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-324)+324=i by omega)) H
  by_cases H330 : i < 336
  · have H:=checkedRow194_330 ⟨i-330,by omega⟩
    exact Eq.mp (congrArg certifiedRow194 (show (i-330)+330=i by omega)) H
  have H:=checkedRow194_336 ⟨i-336,by omega⟩
  exact Eq.mp (congrArg certifiedRow194 (show (i-336)+336=i by omega)) H


private theorem factor_member194 {d p:ℕ} (L:List ℕ)
    (hp:p.Prime)(hP:4096 < p)(hd:p∣L.prod)
    (hSafe:∀ t∈L,safeFactor194 d t):
    safeFactor194 d p := by
  induction L with
  | nil=>exfalso;exact hp.not_dvd_one (by simpa only[List.prod_nil] using hd)
  | cons t L ih=>
    rw[List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · have hT:=hSafe t List.mem_cons_self
      obtain ⟨h0,hS⟩:=hT
      rcases hS with hS|hS
      · exact False.elim ((not_le_of_gt (show t<p by omega)) (Nat.le_of_dvd h0 h))
      · have E: p=t := (Nat.prime_dvd_prime_iff_eq hp hS.1).mp h
        rw[E]
        exact ⟨h0,Or.inr hS⟩
    · apply ih h
      intro v hv
      exact hSafe v (List.mem_cons_of_mem _ hv)

private def carrier197 (r:ℕ):ℕ:=r^2*(r-1)+6*r+6

private theorem prime_le_product_factor197 {q M:ℕ}(L:List ℕ)
    (hq:q.Prime)(hD:q∣L.prod)(hL:∀ t∈L,0<t ∧ t≤M):q≤M := by
  induction L with
  | nil=>exact False.elim (hq.not_dvd_one (by simpa only[List.prod_nil] using hD))
  | cons t L ih =>
    rw[List.prod_cons] at hD
    rcases hq.dvd_mul.mp hD with h|h
    · have hT:=hL t List.mem_cons_self
      exact (Nat.le_of_dvd hT.1 h).trans hT.2
    · exact ih h (fun t ht=>hL t (List.mem_cons_of_mem _ ht))

private theorem prime47517409197 : Nat.Prime 47517409 :=
  cert195 47517409 17 [2,2,2,2,2,3,3,3,43,1279] (by decide +kernel)
    ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
      by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,True.intro⟩

private theorem special_elim197 {r p q B d:ℕ}
    (hd:d=p-r)(hrp:r<p)(hpq:p<q)(hq:q.Prime)(hq3:q%3=2)
    (hBM:B*(p*q)=carrier197 r)(hLow:r*(p-1)<d*q)
    (hE:special197 d p):False := by
  unfold special197 at hE
  rcases hE with ⟨hd0,hp0⟩|⟨hd0,hp0⟩|⟨hd0,hp0⟩|⟨hd0,hp0⟩
  · have hr0:r=162611:=by omega
    subst r
    subst p
    subst d
    norm_num[carrier197] at hBM
    have H:q∣2*277*47517409 := by
      refine ⟨B,?_⟩
      nlinarith only[hBM]
    rcases hq.dvd_mul.mp H with H|H
    · have I:=Nat.le_of_dvd (by decide:0 < 2*277) H
      omega
    · have I: q=47517409 := (Nat.prime_dvd_prime_iff_eq hq prime47517409197).mp H
      omega
  · have hr0:r=15055571:=by omega
    subst r
    subst p
    subst d
    norm_num[carrier197] at hBM hLow
    have H:q∣([2,5647,36913,543679]:List ℕ).prod := by
      refine ⟨B,?_⟩
      norm_num
      nlinarith only[hBM]
    have I:=prime_le_product_factor197 [2,5647,36913,543679] hq H
      (by decide:∀ t∈[2,5647,36913,543679],0<t ∧ t≤543679)
    omega
  · have hr0:r=39272579:=by omega
    subst r
    subst p
    subst d
    norm_num[carrier197] at hBM hLow
    have H:q∣([2,7,23,881,5436645259]:List ℕ).prod := by
      refine ⟨B,?_⟩
      norm_num
      nlinarith only[hBM]
    have I:=prime_le_product_factor197 [2,7,23,881,5436645259] hq H
      (by decide:∀ t∈[2,7,23,881,5436645259],0<t ∧ t≤5436645259)
    omega
  · have hr0:r=70410467:=by omega
    subst r
    subst p
    subst d
    norm_num[carrier197] at hBM hLow
    have H:q∣([2,24696757,100367623]:List ℕ).prod := by
      refine ⟨B,?_⟩
      norm_num
      nlinarith only[hBM]
    have I:=prime_le_product_factor197 [2,24696757,100367623] hq H
      (by decide:∀ t∈[2,24696757,100367623],0<t ∧ t≤100367623)
    omega

private theorem composite_elim197 {r:ℕ}(hR:4096≤r)(hr:r.Prime)(h:smallComposite197 r):False := by
  unfold smallComposite197 at h
  rcases h with h|h|h|h|h|h|h|h
  · exact (Nat.not_prime_of_dvd_of_lt h (by decide:2 ≤ 5) (by omega)) hr
  · exact (Nat.not_prime_of_dvd_of_lt h (by decide:2 ≤ 7) (by omega)) hr
  · exact (Nat.not_prime_of_dvd_of_lt h (by decide:2 ≤ 11) (by omega)) hr
  · exact (Nat.not_prime_of_dvd_of_lt h (by decide:2 ≤ 13) (by omega)) hr
  · exact (Nat.not_prime_of_dvd_of_lt h (by decide:2 ≤ 19) (by omega)) hr
  · exact (Nat.not_prime_of_dvd_of_lt h (by decide:2 ≤ 29) (by omega)) hr
  · exact (Nat.not_prime_of_dvd_of_lt h (by decide:2 ≤ 41) (by omega)) hr
  · exact (Nat.not_prime_of_dvd_of_lt h (by decide:2 ≤ 53) (by omega)) hr

/-- All 339 small gap values are now excluded, not merely those below
sixty times the support cardinality. -/
theorem gap_2040197 {r p q k B:ℕ}
    (hR:4096 ≤ r)(hr:r.Prime)(hrp:r<p)(hp:p.Prime)
    (hpq:p<q)(hq:q.Prime)(hq3:q%3=2)(hk:4 ≤ k)
    (hr48:r%48=35)(hd6:6∣p-r)
    (hDy:2^k∣primCarrier178 r)(hD:p∣gapCarrier194 (p-r))
    (hBM:B*(p*q)=carrier197 r)(hLow:r*(p+q-1)<p*q):
    2040 ≤ p-r := by
  by_contra! hCap
  let d:=p-r
  have hd0:0 < d:=by dsimp[d];omega
  have hd6':6∣d:=hd6
  obtain ⟨j,hj⟩:=hd6'
  have hj0:1 ≤ j:=by omega
  have hjHi:j-1<339:=by dsimp[d] at *;omega
  have hdEq:6*((j-1)+1)=d:=by omega
  have C:=checkedRows194 (j-1) hjHi
  unfold certifiedRow194 at C
  rw[hdEq] at C
  let L:=factors194[j-1]!
  have hL:L.prod=gapCarrier194 d:=C.1
  have hD1:p∣L.prod:=by rw[hL];exact hD
  have hS:=factor_member194 L hp (show 4096<p by omega) hD1 C.2
  obtain ⟨_,hS⟩:=hS
  have hPD:p-d=r:=by dsimp[d];omega
  rcases hS with hS|⟨_,hS⟩
  · omega
  rcases hS with hS|hS|hS|hS|hS
  · rw[hPD] at hS
    omega
  · rw[hPD] at hS
    exact hS hr48
  · rw[hPD] at hS
    have H:2^4∣primCarrier178 r:=(pow_dvd_pow 2 hk).trans hDy
    exact hS H
  · rw[hPD] at hS
    exact composite_elim197 hR hr hS
  · have E:r*(p+q-1)+d*q=p*q+r*(p-1):=by
      dsimp[d]
      zify[show 1 ≤ p by omega,show 1 ≤ p+q by omega,hrp.le]
      ring
    have hLow2:r*(p-1)<d*q:=by omega
    exact special_elim197 (r:=r) (p:=p) (q:=q) (B:=B) (d:=d)
      rfl hrp hpq hq hq3 hBM hLow2 hS

/-- If two odd inputs have dyadically divisible quartic values, their
difference is divisible by the same power of two: the difference
quotient is odd. This is the unique odd Hensel branch without iteration. -/
private theorem dyadic_root_lower196 {r z n:ℕ}
    (hr:Odd r)(hz:Odd z)(hn:0 < n)(hzCap:z < 2^n)
    (hR:2^n∣primCarrier178 r)(hZ:2^n∣primCarrier178 z):z ≤ r := by
  by_contra! h
  let C:=z^3+z^2*r+z*r^2+r^3+4*(z+r)+7
  have E:primCarrier178 z=primCarrier178 r+(z-r)*C := by
    unfold primCarrier178
    dsimp[C]
    zify[h.le]
    ring
  have D:2^n∣(z-r)*C := by
    have H:=Nat.dvd_sub hZ hR
    rw[E,Nat.add_sub_cancel_left] at H
    exact H
  have hr2:=Nat.odd_iff.mp hr
  have hz2:=Nat.odd_iff.mp hz
  have hC:Odd C := by
    rw[Nat.odd_iff]
    dsimp[C]
    norm_num[Nat.add_mod,Nat.mul_mod,Nat.pow_mod,hr2,hz2]
  have hCo:(2^n).Coprime C := (Nat.coprime_pow_left_iff hn 2 C).mpr (Nat.coprime_two_left.mpr hC)
  have hD:2^n∣z-r:=hCo.dvd_of_dvd_mul_right D
  have hlt:0 < z-r:=by omega
  have H:=Nat.le_of_dvd hlt hD
  omega

private theorem growth_cubic196 (n:ℕ):
    2*(62*(200+n))^12 < 2^(200+n) := by
  induction n with
  | zero=>norm_num
  | succ n ih =>
    have h:128*(200+n+1) ≤ 129*(200+n) := by omega
    have hpow:=Nat.pow_le_pow_left h 12
    norm_num [mul_pow] at hpow
    have hG:(200+n+1)^12 ≤ 2*(200+n)^12 := by omega
    have I:=Nat.mul_le_mul_left (2*(62:ℕ)^12) hG
    have J:=Nat.mul_lt_mul_of_pos_left ih (by decide:0 < (2:ℕ))
    have E:200+(n+1)=(200+n)+1 := by omega
    rw[E,pow_succ]
    change 2*(62*(200+n+1))^12 < 2^(200+n)*2
    have I1:2*(62*(200+n+1))^12 ≤ 2*(2*(62*(200+n))^12) := by
      simpa only[mul_pow,mul_assoc,mul_left_comm,mul_comm] using I
    exact I1.trans_lt (by simpa only[mul_comm] using J)

private theorem prim_bound196 {r:ℕ}(hr:4096 ≤ r):primCarrier178 r < 2*r^4 := by
  have hR1:=Nat.mul_le_mul_right r hr
  have hR2:=Nat.mul_le_mul_right (r^2) hr
  have hR3:=Nat.mul_le_mul_right (r^3) hr
  unfold primCarrier178
  nlinarith only[hR1,hR2,hR3,hr]

private theorem gap_cubic196 {r p:ℕ}(hrp:r < p)
    (hD:p∣gapCarrier194 (p-r)):
    r < (p-r+2)^3 := by
  let d:=p-r
  have hd:0 < d:=by dsimp[d];omega
  have hPos:0 < gapCarrier194 d := by
    unfold gapCarrier194
    have H:1 ≤ d:=hd
    have I:1 ≤ d^3:=by simpa using Nat.pow_le_pow_left H 3
    have J:1 ≤ d^2:=by simpa using Nat.pow_le_pow_left H 2
    omega
  have hP:=Nat.le_of_dvd hPos hD
  have hG:gapCarrier194 d < (d+2)^3 := by
    unfold gapCarrier194
    have H:6 ≤ d^3+d^2+6*d:=by nlinarith only[hd,Nat.zero_le (d^3),Nat.zero_le (d^2)]
    zify[H]
    nlinarith
  exact (hrp.trans_le hP).trans hG

private theorem small_gap_cap196 {r p k:ℕ}
    (hr:4096 ≤ r)(hro:Odd r)(hrp:r < p)(hk:4 ≤ k)
    (hD:p∣gapCarrier194 (p-r))(hDy:2^k∣primCarrier178 r)
    (hGap:p-r < 60*k):k < 34 ∧ p-r < 2040 := by
  have hR:=gap_cubic196 hrp hD
  have hR2:r < (62*k)^3 := hR.trans_le (Nat.pow_le_pow_left (by omega) 3)
  have hR4:=Nat.pow_lt_pow_left hR2 (by decide:4≠0)
  rw[←pow_mul] at hR4
  change r^4 < (62*k)^12 at hR4
  have hP:=prim_bound196 hr
  have hP0:0 < primCarrier178 r:=by unfold primCarrier178;omega
  have hPow:=Nat.le_of_dvd hP0 hDy
  have hK:k < 200 := by
    by_contra! h
    have H:=growth_cubic196 (k-200)
    rw[show 200+(k-200)=k by omega] at H
    nlinarith only[hR4,hP,hPow,H]
  have hR200:r < (62*200)^3 := hR2.trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_left 62 hK.le) 3)
  have h44:k < 44 := by
    by_contra! h
    have H:=dyadic_root_lower196 hro (by decide:Odd 9375873695315) (by decide:0 < 44)
      (by decide:9375873695315 < 2^44) ((pow_dvd_pow 2 h).trans hDy)
      (by decide:2^44∣primCarrier178 9375873695315)
    norm_num at hR200
    omega
  have hR44:r < (60*44+2)^3 := hR.trans_le (Nat.pow_le_pow_left (by omega) 3)
  have h35:k < 35 := by
    by_contra! h
    have H:=dyadic_root_lower196 hro (by decide:Odd 30024859219) (by decide:0 < 35)
      (by decide:30024859219 < 2^35) ((pow_dvd_pow 2 h).trans hDy)
      (by decide:2^35∣primCarrier178 30024859219)
    norm_num at hR44
    omega
  have hR35:r < (60*35+2)^3 := hR.trans_le (Nat.pow_le_pow_left (by omega) 3)
  have h34:k < 34 := by
    by_contra! h
    have H:=dyadic_root_lower196 hro (by decide:Odd 12844990035) (by decide:0 < 34)
      (by decide:12844990035 < 2^34) ((pow_dvd_pow 2 h).trans hDy)
      (by decide:2^34∣primCarrier178 12844990035)
    norm_num at hR35
    omega
  exact ⟨h34,by omega⟩

private theorem growth_quartic196 (n:ℕ):
    2*(340*(64+n))^4 < 2^(64+n) := by
  induction n with
  | zero=>norm_num
  | succ n ih =>
    have h:32*(64+n+1) ≤ 33*(64+n) := by omega
    have hpow:=Nat.pow_le_pow_left h 4
    norm_num [mul_pow] at hpow
    have hG:(64+n+1)^4 ≤ 2*(64+n)^4 := by omega
    have I:=Nat.mul_le_mul_left (2*(340:ℕ)^4) hG
    have J:=Nat.mul_lt_mul_of_pos_left ih (by decide:0 < (2:ℕ))
    have E:64+(n+1)=(64+n)+1 := by omega
    rw[E,pow_succ]
    change 2*(340*(64+n+1))^4 < 2^(64+n)*2
    have I1:2*(340*(64+n+1))^4 ≤ 2*(2*(340*(64+n))^4) := by
      simpa only[mul_pow,mul_assoc,mul_left_comm,mul_comm] using I
    exact I1.trans_lt (by simpa only[mul_comm] using J)

theorem support_card_340196 {r k:ℕ}(hr:4096 ≤ r)(hro:Odd r)
    (hDy:2^k∣primCarrier178 r):340*k ≤ r := by
  by_contra! hlt
  have hR4:=Nat.pow_lt_pow_left hlt (by decide:4≠0)
  have hP:=prim_bound196 hr
  have hP0:0 < primCarrier178 r:=by unfold primCarrier178;omega
  have hPow:=Nat.le_of_dvd hP0 hDy
  have hK:k < 64 := by
    by_contra! h
    have H:=growth_quartic196 (k-64)
    rw[show 64+(k-64)=k by omega] at H
    nlinarith only[hR4,hP,hPow,H]
  have h15:k < 15 := by
    by_contra! h
    have H:=dyadic_root_lower196 hro (by decide:Odd 32339) (by decide:0 < 15)
      (by decide:32339 < 2^15) ((pow_dvd_pow 2 h).trans hDy)
      (by decide:2^15∣primCarrier178 32339)
    omega
  have h13:k < 13 := by
    by_contra! h
    have H:=dyadic_root_lower196 hro (by decide:Odd 7763) (by decide:0 < 13)
      (by decide:7763 < 2^13) ((pow_dvd_pow 2 h).trans hDy)
      (by decide:2^13∣primCarrier178 7763)
    omega
  omega

/-- The arithmetic cap and absolute gap exclusion imply the
uniform cardinality gap as well. -/
theorem sixty_gap197 {r p k:ℕ}(hr:4096 ≤ r)(hro:Odd r)
    (hrp:r < p)(hk:4 ≤ k)(hD:p∣gapCarrier194 (p-r))
    (hDy:2^k∣primCarrier178 r)(hCap:2040 ≤ p-r):
    60*k ≤ p-r := by
  by_contra! h
  have hc:=small_gap_cap196 hr hro hrp hk hD hDy h
  omega

private theorem growth_cubic199 (n:ℕ):
    2*(242*(200+n))^12 < 2^(200+n) := by
  induction n with
  | zero=>norm_num
  | succ n ih =>
    have h:128*(200+n+1) ≤ 129*(200+n) := by omega
    have hpow:=Nat.pow_le_pow_left h 12
    norm_num [mul_pow] at hpow
    have hG:(200+n+1)^12 ≤ 2*(200+n)^12 := by omega
    have I:=Nat.mul_le_mul_left (2*(242:ℕ)^12) hG
    have J:=Nat.mul_lt_mul_of_pos_left ih (by decide:0 < (2:ℕ))
    have E:200+(n+1)=(200+n)+1 := by omega
    rw[E,pow_succ]
    change 2*(242*(200+n+1))^12 < 2^(200+n)*2
    have I1:2*(242*(200+n+1))^12 ≤ 2*(2*(242*(200+n))^12) := by
      simpa only[mul_pow,mul_assoc,mul_left_comm,mul_comm] using I
    exact I1.trans_lt (by simpa only[mul_comm] using J)

private theorem dyadic_modeq198 {r z n:ℕ}
    (hr:Odd r)(hz:Odd z)(hn:0 < n)(hzCap:z < 2^n)
    (hR:2^n∣primCarrier178 r)(hZ:2^n∣primCarrier178 z):r ≡ z [MOD 2^n] := by
  have h:=dyadic_root_lower196 hr hz hn hzCap hR hZ
  let C:=r^3+r^2*z+r*z^2+z^3+4*(r+z)+7
  have E:primCarrier178 r=primCarrier178 z+(r-z)*C := by
    unfold primCarrier178
    dsimp[C]
    zify[h]
    ring
  have D:2^n∣(r-z)*C := by
    have H:=Nat.dvd_sub hR hZ
    rw[E,Nat.add_sub_cancel_left] at H
    exact H
  have hr2:=Nat.odd_iff.mp hr
  have hz2:=Nat.odd_iff.mp hz
  have hC:Odd C := by
    rw[Nat.odd_iff]
    dsimp[C]
    norm_num[Nat.add_mod,Nat.mul_mod,Nat.pow_mod,hr2,hz2]
  have hCo:(2^n).Coprime C := (Nat.coprime_pow_left_iff hn 2 C).mpr (Nat.coprime_two_left.mpr hC)
  have hD:2^n∣r-z:=hCo.dvd_of_dvd_mul_right D
  exact (Nat.modEq_of_dvd' h hD).symm


private theorem crt_root199 {r k z w:ℕ}(hr:Odd r)(hr3:r%3=2)(hk:0 < k)
    (hz:Odd z)(hzCap:z < 2^k)(hR:2^k∣primCarrier178 r)(hZ:2^k∣primCarrier178 z)
    (hzw:z ≡ w [MOD 2^k])(hw3:w%3=2):r ≡ w [MOD 3*2^k] := by
  have h1:=dyadic_modeq198 hr hz hk hzCap hR hZ
  have h2:r ≡ w [MOD 3]:=hr3.trans hw3.symm
  have hCo:Nat.Coprime 3 (2^k):=(Nat.coprime_pow_right_iff hk 3 2).mpr (by decide)
  exact (Nat.modEq_and_modEq_iff_modEq_mul hCo).mp ⟨h2,h1.trans hzw⟩

private theorem root_le199 {r w M:ℕ}(h:r ≡ w [MOD M])(hw:w < M):w ≤ r := by
  change r%M=w%M at h
  rw[Nat.mod_eq_of_lt hw] at h
  rw[←h]
  exact Nat.mod_le _ _

private theorem small_gap_cap199 {r p k:ℕ}
    (hr:4096 ≤ r)(hro:Odd r)(hr3:r%3=2)(hrp:r < p)(hk:4 ≤ k)
    (hD:p∣gapCarrier194 (p-r))(hDy:2^k∣primCarrier178 r)
    (hGap:p-r < 240*k):k < 40 := by
  have hR:=gap_cubic196 hrp hD
  have hR2:r < (242*k)^3 := hR.trans_le (Nat.pow_le_pow_left (by omega) 3)
  have hR4:=Nat.pow_lt_pow_left hR2 (by decide:4≠0)
  rw[←pow_mul] at hR4
  change r^4 < (242*k)^12 at hR4
  have hP:=prim_bound196 hr
  have hP0:0 < primCarrier178 r:=by unfold primCarrier178;omega
  have hPow:=Nat.le_of_dvd hP0 hDy
  have hK:k < 200 := by
    by_contra! h
    have H:=growth_cubic199 (k-200)
    rw[show 200+(k-200)=k by omega] at H
    nlinarith only[hR4,hP,hPow,H]
  have hR200:r < (242*200)^3 := hR2.trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_left 242 hK.le) 3)


  have h51:k < 51 := by
    by_contra! h
    have H:=dyadic_root_lower196 hro (by decide:Odd 1223236710760019) (by decide:0 < 51)
      (by decide:1223236710760019 < 2^51) ((pow_dvd_pow 2 h).trans hDy)
      (by decide:2^51∣primCarrier178 1223236710760019)
    norm_num at hR200
    omega
  have hR51:r < (240*51+2)^3 := hR.trans_le (Nat.pow_le_pow_left (by omega) 3)
  by_contra! h
  have H:=crt_root199 hro hr3 (by decide:0 < 40) (by decide:Odd 579780673107)
    (by decide:579780673107 < 2^40) ((pow_dvd_pow 2 h).trans hDy)
    (by decide:2^40∣primCarrier178 579780673107)
    (by decide:579780673107 ≡ 2778803928659 [MOD 2^40]) (by decide:2778803928659%3=2)
  have L:=root_le199 H (by decide:2778803928659 < 3*2^40)
  norm_num at hR51
  omega


private def smoothCarrier199:ℕ:=857817775342842654119082271681232625157781520279485619859655650377269452553147589377440291360451408450375885342336584306157196834693696475322289288497426025679637332563368786442675207626794560187968867971521143307702077526646451464709187326100832876325702818980773671781454170250523018608495319068138257481070252817559459476987034665712738139286205234756808218860701203611083152093501947437109101726968262861606263662435022840944191408424615936000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 10000 in
private theorem smoothCarrier_eq199:smoothCarrier199=Nat.factorial 256 := by decide

private def reducedGap199 (d:ℕ):ℕ :=
  gapCarrier194 d / (gapCarrier194 d).gcd smoothCarrier199

private def quotResidue199 (k w d:ℕ):ℕ :=
  (reducedGap199 d * modpow194 (3*2^k) (w+d) (2^k-1)) % (3*2^k)

private def quotTest199 (G d b e:ℕ):Bool :=
  decide (e=0 ∨ b < e ∨ ¬e∣G ∨ G/e-d < 4096 ∨ 11∣G/e-d)

private def quotCertificate199 (k w d:ℕ):Bool :=
  let M := 3*2^k
  let G := reducedGap199 d
  let den := max 4096 w+d
  if den>G then true else
    let e0 := quotResidue199 k w d
    let b := G/den
    ((w+d)*e0 % M == G % M) &&
      (List.range (b/M+1)).all (fun i=>quotTest199 G d b (e0+M*i))

private theorem quotient_exclusion199 {r p k w:ℕ}
    (hr:4096 ≤ r)(hrPrime:r.Prime)(hpPrime:p.Prime)(hrp:r < p)(hk:0 < k)
    (hwOdd:Odd w)(hw3:w%3=2)(hwCap:w < 3*2^k)
    (hR:r ≡ w [MOD 3*2^k])(hD:p∣gapCarrier194 (p-r))(h6:6∣p-r)
    (cert:quotCertificate199 k w (p-r)=true):False := by
  let d:=p-r
  let M:=3*2^k
  let G:=reducedGap199 d
  let den:=max 4096 w+d
  let b:=G/den
  let e0:=quotResidue199 k w d
  have hd:0 < d:=by dsimp[d];omega
  have hp0:0 < p:=by omega
  have hp:p=r+d:=by dsimp[d];omega
  have hG0:0 < gapCarrier194 d := by
    dsimp[gapCarrier194]
    have H:1 ≤ d:=hd
    have I:1 ≤ d^3:=by simpa using Nat.pow_le_pow_left H 3
    have J:1 ≤ d^2:=by simpa using Nat.pow_le_pow_left H 2
    omega
  have hSmooth:p.Coprime smoothCarrier199 := hpPrime.coprime_iff_not_dvd.mpr (by
    rw[smoothCarrier_eq199,hpPrime.dvd_factorial]
    omega)
  have hCo:p.Coprime ((gapCarrier194 d).gcd smoothCarrier199):=
    hSmooth.of_dvd_right (Nat.gcd_dvd_right _ _)
  have hMul:(gapCarrier194 d).gcd smoothCarrier199 * G=gapCarrier194 d:=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hG:0 < G := by
    by_contra! h
    have H:G=0:=by omega
    rw[H,Nat.mul_zero] at hMul
    omega
  have hDP:p∣G := by
    apply hCo.dvd_of_dvd_mul_left
    rw[hMul]
    exact hD
  obtain ⟨e,he⟩:=hDP
  have he0:0 < e:=by
    by_contra! h
    have E:e=0:=by omega
    rw[E,Nat.mul_zero] at he
    omega
  have hwR:=root_le199 hR hwCap
  have hMax:max 4096 w ≤ r:=max_le hr hwR
  have hDen:den ≤ p:=by dsimp[den];omega
  have hDen0:0 < den:=by dsimp[den];have H:=le_max_left 4096 w;omega
  have hPG:p ≤ G:=Nat.le_of_dvd hG ⟨e,he⟩
  have hDG:den ≤ G:=hDen.trans hPG
  change quotCertificate199 k w d=true at cert
  change (if den>G then true else
    ((w+d)*e0 % M == G % M) &&
      (List.range (b/M+1)).all (fun i=>quotTest199 G d b (e0+M*i)))=true at cert
  rw[if_neg (not_lt.mpr hDG),Bool.and_eq_true,beq_iff_eq] at cert
  obtain ⟨hRes,hNo⟩:=cert
  have hE1:e ≤ b:=by
    apply (Nat.le_div_iff_mul_le hDen0).2
    have hM:=Nat.mul_le_mul_right e hDen
    rw[←he] at hM
    simpa [mul_comm] using hM
  have hEq2:p ≡ w+d [MOD M]:=by
    rw[hp]
    exact hR.add_right d
  have hEq3:G ≡ (w+d)*e [MOD M]:=by
    rw[he]
    exact hEq2.mul_right e
  have hEq4:(w+d)*e0 ≡ G [MOD M]:=hRes
  have hOdd:Odd (w+d):=by
    have H:=Nat.odd_iff.mp hwOdd
    rw[Nat.odd_iff]
    change 6∣d at h6
    omega
  have hCo2:(2^k).Coprime (w+d):=
    (Nat.coprime_pow_left_iff hk 2 (w+d)).mpr (Nat.coprime_two_left.mpr hOdd)
  have hCo3:Nat.Coprime 3 (w+d):=Nat.prime_three.coprime_iff_not_dvd.mpr (by
    change 6∣d at h6
    omega)
  have hCo:M.Coprime (w+d):=Nat.Coprime.mul_left hCo3 hCo2
  have hEq5:=Nat.ModEq.cancel_left_of_coprime hCo (hEq3.symm.trans hEq4.symm)
  have hM0:0 < M:=by dsimp[M];positivity
  have hE0:e0 < M:=Nat.mod_lt _ hM0
  have hEM:e%M=e0:=by
    change e%M=e0%M at hEq5
    simpa [Nat.mod_eq_of_lt hE0] using hEq5
  have hEE:e0+M*(e/M)=e:=by
    rw[←hEM]
    exact Nat.mod_add_div e M
  have hI:e/M < b/M+1:=Nat.lt_succ_of_le (Nat.div_le_div_right hE1)
  have ht:=List.all_eq_true.mp hNo (e/M) (List.mem_range.mpr hI)
  rw[hEE] at ht
  have hn: e=0 ∨ b < e ∨ ¬e∣G ∨ G/e-d < 4096 ∨ 11∣G/e-d :=
    of_decide_eq_true ht
  have hDvd:e∣G:=⟨p,by simpa [mul_comm] using he⟩
  have hQ:G/e-d=r:=by
    rw[he,Nat.mul_div_cancel p he0]
    dsimp[d]
    omega
  rcases hn with h0|hLarge|hNd|hSmall|h11
  · omega
  · omega
  · exact hNd hDvd
  · rw[hQ] at hSmall
    omega
  · rw[hQ] at h11
    exact (Nat.not_prime_of_dvd_of_lt h11 (by decide:2 ≤ 11) (by omega)) hrPrime

private theorem cert_block199 (k w a n j:ℕ)
    (h0:a ≤ j)(h1:j < a+n)
    (h:(List.range n).all (fun i=>quotCertificate199 k w (6*(i+a)))=true):
    quotCertificate199 k w (6*j)=true := by
  have H:=List.all_eq_true.mp h (j-a) (List.mem_range.mpr (show j-a < n by omega))
  rwa[show j-a+a=j by omega] at H

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_10_340 : (List.range 5).all (fun i=>quotCertificate199 10 1619 (6*(i+340)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_10_345 : (List.range 5).all (fun i=>quotCertificate199 10 1619 (6*(i+345)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_10_350 : (List.range 5).all (fun i=>quotCertificate199 10 1619 (6*(i+350)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_10_355 : (List.range 5).all (fun i=>quotCertificate199 10 1619 (6*(i+355)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_10_360 : (List.range 5).all (fun i=>quotCertificate199 10 1619 (6*(i+360)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_10_365 : (List.range 5).all (fun i=>quotCertificate199 10 1619 (6*(i+365)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_10_370 : (List.range 5).all (fun i=>quotCertificate199 10 1619 (6*(i+370)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_10_375 : (List.range 5).all (fun i=>quotCertificate199 10 1619 (6*(i+375)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_10_380 : (List.range 5).all (fun i=>quotCertificate199 10 1619 (6*(i+380)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_10_385 : (List.range 5).all (fun i=>quotCertificate199 10 1619 (6*(i+385)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_10_390 : (List.range 5).all (fun i=>quotCertificate199 10 1619 (6*(i+390)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_10_395 : (List.range 5).all (fun i=>quotCertificate199 10 1619 (6*(i+395)))=true := by decide
private theorem cert199_10 (d:ℕ)(h0:2040 ≤ d)(h1:d < 2400)(h6:6∣d):quotCertificate199 10 1619 d=true := by
  obtain ⟨j,hj⟩:=h6
  rw[hj]
  by_cases H340:j < 345
  · exact cert_block199 10 1619 340 5 j (by omega) (by omega) qc199_10_340
  by_cases H345:j < 350
  · exact cert_block199 10 1619 345 5 j (by omega) (by omega) qc199_10_345
  by_cases H350:j < 355
  · exact cert_block199 10 1619 350 5 j (by omega) (by omega) qc199_10_350
  by_cases H355:j < 360
  · exact cert_block199 10 1619 355 5 j (by omega) (by omega) qc199_10_355
  by_cases H360:j < 365
  · exact cert_block199 10 1619 360 5 j (by omega) (by omega) qc199_10_360
  by_cases H365:j < 370
  · exact cert_block199 10 1619 365 5 j (by omega) (by omega) qc199_10_365
  by_cases H370:j < 375
  · exact cert_block199 10 1619 370 5 j (by omega) (by omega) qc199_10_370
  by_cases H375:j < 380
  · exact cert_block199 10 1619 375 5 j (by omega) (by omega) qc199_10_375
  by_cases H380:j < 385
  · exact cert_block199 10 1619 380 5 j (by omega) (by omega) qc199_10_380
  by_cases H385:j < 390
  · exact cert_block199 10 1619 385 5 j (by omega) (by omega) qc199_10_385
  by_cases H390:j < 395
  · exact cert_block199 10 1619 390 5 j (by omega) (by omega) qc199_10_390
  exact cert_block199 10 1619 395 5 j (by omega) (by omega) qc199_10_395
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_12_340 : (List.range 10).all (fun i=>quotCertificate199 12 7763 (6*(i+340)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_12_350 : (List.range 10).all (fun i=>quotCertificate199 12 7763 (6*(i+350)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_12_360 : (List.range 10).all (fun i=>quotCertificate199 12 7763 (6*(i+360)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_12_370 : (List.range 10).all (fun i=>quotCertificate199 12 7763 (6*(i+370)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_12_380 : (List.range 10).all (fun i=>quotCertificate199 12 7763 (6*(i+380)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_12_390 : (List.range 10).all (fun i=>quotCertificate199 12 7763 (6*(i+390)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_12_400 : (List.range 10).all (fun i=>quotCertificate199 12 7763 (6*(i+400)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_12_410 : (List.range 10).all (fun i=>quotCertificate199 12 7763 (6*(i+410)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_12_420 : (List.range 10).all (fun i=>quotCertificate199 12 7763 (6*(i+420)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_12_430 : (List.range 10).all (fun i=>quotCertificate199 12 7763 (6*(i+430)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_12_440 : (List.range 10).all (fun i=>quotCertificate199 12 7763 (6*(i+440)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_12_450 : (List.range 10).all (fun i=>quotCertificate199 12 7763 (6*(i+450)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_12_460 : (List.range 10).all (fun i=>quotCertificate199 12 7763 (6*(i+460)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_12_470 : (List.range 10).all (fun i=>quotCertificate199 12 7763 (6*(i+470)))=true := by decide
private theorem cert199_12 (d:ℕ)(h0:2040 ≤ d)(h1:d < 2880)(h6:6∣d):quotCertificate199 12 7763 d=true := by
  obtain ⟨j,hj⟩:=h6
  rw[hj]
  by_cases H340:j < 350
  · exact cert_block199 12 7763 340 10 j (by omega) (by omega) qc199_12_340
  by_cases H350:j < 360
  · exact cert_block199 12 7763 350 10 j (by omega) (by omega) qc199_12_350
  by_cases H360:j < 370
  · exact cert_block199 12 7763 360 10 j (by omega) (by omega) qc199_12_360
  by_cases H370:j < 380
  · exact cert_block199 12 7763 370 10 j (by omega) (by omega) qc199_12_370
  by_cases H380:j < 390
  · exact cert_block199 12 7763 380 10 j (by omega) (by omega) qc199_12_380
  by_cases H390:j < 400
  · exact cert_block199 12 7763 390 10 j (by omega) (by omega) qc199_12_390
  by_cases H400:j < 410
  · exact cert_block199 12 7763 400 10 j (by omega) (by omega) qc199_12_400
  by_cases H410:j < 420
  · exact cert_block199 12 7763 410 10 j (by omega) (by omega) qc199_12_410
  by_cases H420:j < 430
  · exact cert_block199 12 7763 420 10 j (by omega) (by omega) qc199_12_420
  by_cases H430:j < 440
  · exact cert_block199 12 7763 430 10 j (by omega) (by omega) qc199_12_430
  by_cases H440:j < 450
  · exact cert_block199 12 7763 440 10 j (by omega) (by omega) qc199_12_440
  by_cases H450:j < 460
  · exact cert_block199 12 7763 450 10 j (by omega) (by omega) qc199_12_450
  by_cases H460:j < 470
  · exact cert_block199 12 7763 460 10 j (by omega) (by omega) qc199_12_460
  exact cert_block199 12 7763 470 10 j (by omega) (by omega) qc199_12_470
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_14_340 : (List.range 30).all (fun i=>quotCertificate199 14 32339 (6*(i+340)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_14_370 : (List.range 30).all (fun i=>quotCertificate199 14 32339 (6*(i+370)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_14_400 : (List.range 30).all (fun i=>quotCertificate199 14 32339 (6*(i+400)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_14_430 : (List.range 30).all (fun i=>quotCertificate199 14 32339 (6*(i+430)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_14_460 : (List.range 30).all (fun i=>quotCertificate199 14 32339 (6*(i+460)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_14_490 : (List.range 30).all (fun i=>quotCertificate199 14 32339 (6*(i+490)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_14_520 : (List.range 30).all (fun i=>quotCertificate199 14 32339 (6*(i+520)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_14_550 : (List.range 10).all (fun i=>quotCertificate199 14 32339 (6*(i+550)))=true := by decide
private theorem cert199_14 (d:ℕ)(h0:2040 ≤ d)(h1:d < 3360)(h6:6∣d):quotCertificate199 14 32339 d=true := by
  obtain ⟨j,hj⟩:=h6
  rw[hj]
  by_cases H340:j < 370
  · exact cert_block199 14 32339 340 30 j (by omega) (by omega) qc199_14_340
  by_cases H370:j < 400
  · exact cert_block199 14 32339 370 30 j (by omega) (by omega) qc199_14_370
  by_cases H400:j < 430
  · exact cert_block199 14 32339 400 30 j (by omega) (by omega) qc199_14_400
  by_cases H430:j < 460
  · exact cert_block199 14 32339 430 30 j (by omega) (by omega) qc199_14_430
  by_cases H460:j < 490
  · exact cert_block199 14 32339 460 30 j (by omega) (by omega) qc199_14_460
  by_cases H490:j < 520
  · exact cert_block199 14 32339 490 30 j (by omega) (by omega) qc199_14_490
  by_cases H520:j < 550
  · exact cert_block199 14 32339 520 30 j (by omega) (by omega) qc199_14_520
  exact cert_block199 14 32339 550 10 j (by omega) (by omega) qc199_14_550
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_16_340 : (List.range 100).all (fun i=>quotCertificate199 16 130643 (6*(i+340)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_16_440 : (List.range 100).all (fun i=>quotCertificate199 16 130643 (6*(i+440)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_16_540 : (List.range 100).all (fun i=>quotCertificate199 16 130643 (6*(i+540)))=true := by decide
private theorem cert199_16 (d:ℕ)(h0:2040 ≤ d)(h1:d < 3840)(h6:6∣d):quotCertificate199 16 130643 d=true := by
  obtain ⟨j,hj⟩:=h6
  rw[hj]
  by_cases H340:j < 440
  · exact cert_block199 16 130643 340 100 j (by omega) (by omega) qc199_16_340
  by_cases H440:j < 540
  · exact cert_block199 16 130643 440 100 j (by omega) (by omega) qc199_16_440
  exact cert_block199 16 130643 540 100 j (by omega) (by omega) qc199_16_540
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_18_340 : (List.range 100).all (fun i=>quotCertificate199 18 720467 (6*(i+340)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_18_440 : (List.range 100).all (fun i=>quotCertificate199 18 720467 (6*(i+440)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_18_540 : (List.range 100).all (fun i=>quotCertificate199 18 720467 (6*(i+540)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_18_640 : (List.range 80).all (fun i=>quotCertificate199 18 720467 (6*(i+640)))=true := by decide
private theorem cert199_18 (d:ℕ)(h0:2040 ≤ d)(h1:d < 4320)(h6:6∣d):quotCertificate199 18 720467 d=true := by
  obtain ⟨j,hj⟩:=h6
  rw[hj]
  by_cases H340:j < 440
  · exact cert_block199 18 720467 340 100 j (by omega) (by omega) qc199_18_340
  by_cases H440:j < 540
  · exact cert_block199 18 720467 440 100 j (by omega) (by omega) qc199_18_440
  by_cases H540:j < 640
  · exact cert_block199 18 720467 540 100 j (by omega) (by omega) qc199_18_540
  exact cert_block199 18 720467 640 80 j (by omega) (by omega) qc199_18_640
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_20_340 : (List.range 100).all (fun i=>quotCertificate199 20 3079763 (6*(i+340)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_20_440 : (List.range 100).all (fun i=>quotCertificate199 20 3079763 (6*(i+440)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_20_540 : (List.range 100).all (fun i=>quotCertificate199 20 3079763 (6*(i+540)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_20_640 : (List.range 100).all (fun i=>quotCertificate199 20 3079763 (6*(i+640)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_20_740 : (List.range 60).all (fun i=>quotCertificate199 20 3079763 (6*(i+740)))=true := by decide
private theorem cert199_20 (d:ℕ)(h0:2040 ≤ d)(h1:d < 4800)(h6:6∣d):quotCertificate199 20 3079763 d=true := by
  obtain ⟨j,hj⟩:=h6
  rw[hj]
  by_cases H340:j < 440
  · exact cert_block199 20 3079763 340 100 j (by omega) (by omega) qc199_20_340
  by_cases H440:j < 540
  · exact cert_block199 20 3079763 440 100 j (by omega) (by omega) qc199_20_440
  by_cases H540:j < 640
  · exact cert_block199 20 3079763 540 100 j (by omega) (by omega) qc199_20_540
  by_cases H640:j < 740
  · exact cert_block199 20 3079763 640 100 j (by omega) (by omega) qc199_20_640
  exact cert_block199 20 3079763 740 60 j (by omega) (by omega) qc199_20_740
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_22_340 : (List.range 100).all (fun i=>quotCertificate199 22 6225491 (6*(i+340)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_22_440 : (List.range 100).all (fun i=>quotCertificate199 22 6225491 (6*(i+440)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_22_540 : (List.range 100).all (fun i=>quotCertificate199 22 6225491 (6*(i+540)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_22_640 : (List.range 100).all (fun i=>quotCertificate199 22 6225491 (6*(i+640)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_22_740 : (List.range 100).all (fun i=>quotCertificate199 22 6225491 (6*(i+740)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_22_840 : (List.range 40).all (fun i=>quotCertificate199 22 6225491 (6*(i+840)))=true := by decide
private theorem cert199_22 (d:ℕ)(h0:2040 ≤ d)(h1:d < 5280)(h6:6∣d):quotCertificate199 22 6225491 d=true := by
  obtain ⟨j,hj⟩:=h6
  rw[hj]
  by_cases H340:j < 440
  · exact cert_block199 22 6225491 340 100 j (by omega) (by omega) qc199_22_340
  by_cases H440:j < 540
  · exact cert_block199 22 6225491 440 100 j (by omega) (by omega) qc199_22_440
  by_cases H540:j < 640
  · exact cert_block199 22 6225491 540 100 j (by omega) (by omega) qc199_22_540
  by_cases H640:j < 740
  · exact cert_block199 22 6225491 640 100 j (by omega) (by omega) qc199_22_640
  by_cases H740:j < 840
  · exact cert_block199 22 6225491 740 100 j (by omega) (by omega) qc199_22_740
  exact cert_block199 22 6225491 840 40 j (by omega) (by omega) qc199_22_840
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_24_340 : (List.range 100).all (fun i=>quotCertificate199 24 43974227 (6*(i+340)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_24_440 : (List.range 100).all (fun i=>quotCertificate199 24 43974227 (6*(i+440)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_24_540 : (List.range 100).all (fun i=>quotCertificate199 24 43974227 (6*(i+540)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_24_640 : (List.range 100).all (fun i=>quotCertificate199 24 43974227 (6*(i+640)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_24_740 : (List.range 100).all (fun i=>quotCertificate199 24 43974227 (6*(i+740)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_24_840 : (List.range 100).all (fun i=>quotCertificate199 24 43974227 (6*(i+840)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_24_940 : (List.range 20).all (fun i=>quotCertificate199 24 43974227 (6*(i+940)))=true := by decide
private theorem cert199_24 (d:ℕ)(h0:2040 ≤ d)(h1:d < 5760)(h6:6∣d):quotCertificate199 24 43974227 d=true := by
  obtain ⟨j,hj⟩:=h6
  rw[hj]
  by_cases H340:j < 440
  · exact cert_block199 24 43974227 340 100 j (by omega) (by omega) qc199_24_340
  by_cases H440:j < 540
  · exact cert_block199 24 43974227 440 100 j (by omega) (by omega) qc199_24_440
  by_cases H540:j < 640
  · exact cert_block199 24 43974227 540 100 j (by omega) (by omega) qc199_24_540
  by_cases H640:j < 740
  · exact cert_block199 24 43974227 640 100 j (by omega) (by omega) qc199_24_640
  by_cases H740:j < 840
  · exact cert_block199 24 43974227 740 100 j (by omega) (by omega) qc199_24_740
  by_cases H840:j < 940
  · exact cert_block199 24 43974227 840 100 j (by omega) (by omega) qc199_24_840
  exact cert_block199 24 43974227 940 20 j (by omega) (by omega) qc199_24_940
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_26_340 : (List.range 100).all (fun i=>quotCertificate199 26 94305875 (6*(i+340)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_26_440 : (List.range 100).all (fun i=>quotCertificate199 26 94305875 (6*(i+440)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_26_540 : (List.range 100).all (fun i=>quotCertificate199 26 94305875 (6*(i+540)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_26_640 : (List.range 100).all (fun i=>quotCertificate199 26 94305875 (6*(i+640)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_26_740 : (List.range 100).all (fun i=>quotCertificate199 26 94305875 (6*(i+740)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_26_840 : (List.range 100).all (fun i=>quotCertificate199 26 94305875 (6*(i+840)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_26_940 : (List.range 100).all (fun i=>quotCertificate199 26 94305875 (6*(i+940)))=true := by decide
private theorem cert199_26 (d:ℕ)(h0:2040 ≤ d)(h1:d < 6240)(h6:6∣d):quotCertificate199 26 94305875 d=true := by
  obtain ⟨j,hj⟩:=h6
  rw[hj]
  by_cases H340:j < 440
  · exact cert_block199 26 94305875 340 100 j (by omega) (by omega) qc199_26_340
  by_cases H440:j < 540
  · exact cert_block199 26 94305875 440 100 j (by omega) (by omega) qc199_26_440
  by_cases H540:j < 640
  · exact cert_block199 26 94305875 540 100 j (by omega) (by omega) qc199_26_540
  by_cases H640:j < 740
  · exact cert_block199 26 94305875 640 100 j (by omega) (by omega) qc199_26_640
  by_cases H740:j < 840
  · exact cert_block199 26 94305875 740 100 j (by omega) (by omega) qc199_26_740
  by_cases H840:j < 940
  · exact cert_block199 26 94305875 840 100 j (by omega) (by omega) qc199_26_840
  exact cert_block199 26 94305875 940 100 j (by omega) (by omega) qc199_26_940
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_28_340 : (List.range 100).all (fun i=>quotCertificate199 28 496959059 (6*(i+340)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_28_440 : (List.range 100).all (fun i=>quotCertificate199 28 496959059 (6*(i+440)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_28_540 : (List.range 100).all (fun i=>quotCertificate199 28 496959059 (6*(i+540)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_28_640 : (List.range 100).all (fun i=>quotCertificate199 28 496959059 (6*(i+640)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_28_740 : (List.range 100).all (fun i=>quotCertificate199 28 496959059 (6*(i+740)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_28_840 : (List.range 100).all (fun i=>quotCertificate199 28 496959059 (6*(i+840)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_28_940 : (List.range 100).all (fun i=>quotCertificate199 28 496959059 (6*(i+940)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_28_1040 : (List.range 80).all (fun i=>quotCertificate199 28 496959059 (6*(i+1040)))=true := by decide
private theorem cert199_28 (d:ℕ)(h0:2040 ≤ d)(h1:d < 6720)(h6:6∣d):quotCertificate199 28 496959059 d=true := by
  obtain ⟨j,hj⟩:=h6
  rw[hj]
  by_cases H340:j < 440
  · exact cert_block199 28 496959059 340 100 j (by omega) (by omega) qc199_28_340
  by_cases H440:j < 540
  · exact cert_block199 28 496959059 440 100 j (by omega) (by omega) qc199_28_440
  by_cases H540:j < 640
  · exact cert_block199 28 496959059 540 100 j (by omega) (by omega) qc199_28_540
  by_cases H640:j < 740
  · exact cert_block199 28 496959059 640 100 j (by omega) (by omega) qc199_28_640
  by_cases H740:j < 840
  · exact cert_block199 28 496959059 740 100 j (by omega) (by omega) qc199_28_740
  by_cases H840:j < 940
  · exact cert_block199 28 496959059 840 100 j (by omega) (by omega) qc199_28_840
  by_cases H940:j < 1040
  · exact cert_block199 28 496959059 940 100 j (by omega) (by omega) qc199_28_940
  exact cert_block199 28 496959059 1040 80 j (by omega) (by omega) qc199_28_1040
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_30_340 : (List.range 100).all (fun i=>quotCertificate199 30 2107571795 (6*(i+340)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_30_440 : (List.range 100).all (fun i=>quotCertificate199 30 2107571795 (6*(i+440)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_30_540 : (List.range 100).all (fun i=>quotCertificate199 30 2107571795 (6*(i+540)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_30_640 : (List.range 100).all (fun i=>quotCertificate199 30 2107571795 (6*(i+640)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_30_740 : (List.range 100).all (fun i=>quotCertificate199 30 2107571795 (6*(i+740)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_30_840 : (List.range 100).all (fun i=>quotCertificate199 30 2107571795 (6*(i+840)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_30_940 : (List.range 100).all (fun i=>quotCertificate199 30 2107571795 (6*(i+940)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_30_1040 : (List.range 100).all (fun i=>quotCertificate199 30 2107571795 (6*(i+1040)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_30_1140 : (List.range 60).all (fun i=>quotCertificate199 30 2107571795 (6*(i+1140)))=true := by decide
private theorem cert199_30 (d:ℕ)(h0:2040 ≤ d)(h1:d < 7200)(h6:6∣d):quotCertificate199 30 2107571795 d=true := by
  obtain ⟨j,hj⟩:=h6
  rw[hj]
  by_cases H340:j < 440
  · exact cert_block199 30 2107571795 340 100 j (by omega) (by omega) qc199_30_340
  by_cases H440:j < 540
  · exact cert_block199 30 2107571795 440 100 j (by omega) (by omega) qc199_30_440
  by_cases H540:j < 640
  · exact cert_block199 30 2107571795 540 100 j (by omega) (by omega) qc199_30_540
  by_cases H640:j < 740
  · exact cert_block199 30 2107571795 640 100 j (by omega) (by omega) qc199_30_640
  by_cases H740:j < 840
  · exact cert_block199 30 2107571795 740 100 j (by omega) (by omega) qc199_30_740
  by_cases H840:j < 940
  · exact cert_block199 30 2107571795 840 100 j (by omega) (by omega) qc199_30_840
  by_cases H940:j < 1040
  · exact cert_block199 30 2107571795 940 100 j (by omega) (by omega) qc199_30_940
  by_cases H1040:j < 1140
  · exact cert_block199 30 2107571795 1040 100 j (by omega) (by omega) qc199_30_1040
  exact cert_block199 30 2107571795 1140 60 j (by omega) (by omega) qc199_30_1140
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_32_340 : (List.range 100).all (fun i=>quotCertificate199 32 8550022739 (6*(i+340)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_32_440 : (List.range 100).all (fun i=>quotCertificate199 32 8550022739 (6*(i+440)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_32_540 : (List.range 100).all (fun i=>quotCertificate199 32 8550022739 (6*(i+540)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_32_640 : (List.range 100).all (fun i=>quotCertificate199 32 8550022739 (6*(i+640)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_32_740 : (List.range 100).all (fun i=>quotCertificate199 32 8550022739 (6*(i+740)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_32_840 : (List.range 100).all (fun i=>quotCertificate199 32 8550022739 (6*(i+840)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_32_940 : (List.range 100).all (fun i=>quotCertificate199 32 8550022739 (6*(i+940)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_32_1040 : (List.range 100).all (fun i=>quotCertificate199 32 8550022739 (6*(i+1040)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_32_1140 : (List.range 100).all (fun i=>quotCertificate199 32 8550022739 (6*(i+1140)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_32_1240 : (List.range 40).all (fun i=>quotCertificate199 32 8550022739 (6*(i+1240)))=true := by decide
private theorem cert199_32 (d:ℕ)(h0:2040 ≤ d)(h1:d < 7680)(h6:6∣d):quotCertificate199 32 8550022739 d=true := by
  obtain ⟨j,hj⟩:=h6
  rw[hj]
  by_cases H340:j < 440
  · exact cert_block199 32 8550022739 340 100 j (by omega) (by omega) qc199_32_340
  by_cases H440:j < 540
  · exact cert_block199 32 8550022739 440 100 j (by omega) (by omega) qc199_32_440
  by_cases H540:j < 640
  · exact cert_block199 32 8550022739 540 100 j (by omega) (by omega) qc199_32_540
  by_cases H640:j < 740
  · exact cert_block199 32 8550022739 640 100 j (by omega) (by omega) qc199_32_640
  by_cases H740:j < 840
  · exact cert_block199 32 8550022739 740 100 j (by omega) (by omega) qc199_32_740
  by_cases H840:j < 940
  · exact cert_block199 32 8550022739 840 100 j (by omega) (by omega) qc199_32_840
  by_cases H940:j < 1040
  · exact cert_block199 32 8550022739 940 100 j (by omega) (by omega) qc199_32_940
  by_cases H1040:j < 1140
  · exact cert_block199 32 8550022739 1040 100 j (by omega) (by omega) qc199_32_1040
  by_cases H1140:j < 1240
  · exact cert_block199 32 8550022739 1140 100 j (by omega) (by omega) qc199_32_1140
  exact cert_block199 32 8550022739 1240 40 j (by omega) (by omega) qc199_32_1240
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_34_340 : (List.range 100).all (fun i=>quotCertificate199 34 47204728403 (6*(i+340)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_34_440 : (List.range 100).all (fun i=>quotCertificate199 34 47204728403 (6*(i+440)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_34_540 : (List.range 100).all (fun i=>quotCertificate199 34 47204728403 (6*(i+540)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_34_640 : (List.range 100).all (fun i=>quotCertificate199 34 47204728403 (6*(i+640)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_34_740 : (List.range 100).all (fun i=>quotCertificate199 34 47204728403 (6*(i+740)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_34_840 : (List.range 100).all (fun i=>quotCertificate199 34 47204728403 (6*(i+840)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_34_940 : (List.range 100).all (fun i=>quotCertificate199 34 47204728403 (6*(i+940)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_34_1040 : (List.range 100).all (fun i=>quotCertificate199 34 47204728403 (6*(i+1040)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_34_1140 : (List.range 100).all (fun i=>quotCertificate199 34 47204728403 (6*(i+1140)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_34_1240 : (List.range 100).all (fun i=>quotCertificate199 34 47204728403 (6*(i+1240)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_34_1340 : (List.range 20).all (fun i=>quotCertificate199 34 47204728403 (6*(i+1340)))=true := by decide
private theorem cert199_34 (d:ℕ)(h0:2040 ≤ d)(h1:d < 8160)(h6:6∣d):quotCertificate199 34 47204728403 d=true := by
  obtain ⟨j,hj⟩:=h6
  rw[hj]
  by_cases H340:j < 440
  · exact cert_block199 34 47204728403 340 100 j (by omega) (by omega) qc199_34_340
  by_cases H440:j < 540
  · exact cert_block199 34 47204728403 440 100 j (by omega) (by omega) qc199_34_440
  by_cases H540:j < 640
  · exact cert_block199 34 47204728403 540 100 j (by omega) (by omega) qc199_34_540
  by_cases H640:j < 740
  · exact cert_block199 34 47204728403 640 100 j (by omega) (by omega) qc199_34_640
  by_cases H740:j < 840
  · exact cert_block199 34 47204728403 740 100 j (by omega) (by omega) qc199_34_740
  by_cases H840:j < 940
  · exact cert_block199 34 47204728403 840 100 j (by omega) (by omega) qc199_34_840
  by_cases H940:j < 1040
  · exact cert_block199 34 47204728403 940 100 j (by omega) (by omega) qc199_34_940
  by_cases H1040:j < 1140
  · exact cert_block199 34 47204728403 1040 100 j (by omega) (by omega) qc199_34_1040
  by_cases H1140:j < 1240
  · exact cert_block199 34 47204728403 1140 100 j (by omega) (by omega) qc199_34_1140
  by_cases H1240:j < 1340
  · exact cert_block199 34 47204728403 1240 100 j (by omega) (by omega) qc199_34_1240
  exact cert_block199 34 47204728403 1340 20 j (by omega) (by omega) qc199_34_1340
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_36_340 : (List.range 100).all (fun i=>quotCertificate199 36 98744335955 (6*(i+340)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_36_440 : (List.range 100).all (fun i=>quotCertificate199 36 98744335955 (6*(i+440)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_36_540 : (List.range 100).all (fun i=>quotCertificate199 36 98744335955 (6*(i+540)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_36_640 : (List.range 100).all (fun i=>quotCertificate199 36 98744335955 (6*(i+640)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_36_740 : (List.range 100).all (fun i=>quotCertificate199 36 98744335955 (6*(i+740)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_36_840 : (List.range 100).all (fun i=>quotCertificate199 36 98744335955 (6*(i+840)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_36_940 : (List.range 100).all (fun i=>quotCertificate199 36 98744335955 (6*(i+940)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_36_1040 : (List.range 100).all (fun i=>quotCertificate199 36 98744335955 (6*(i+1040)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_36_1140 : (List.range 100).all (fun i=>quotCertificate199 36 98744335955 (6*(i+1140)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_36_1240 : (List.range 100).all (fun i=>quotCertificate199 36 98744335955 (6*(i+1240)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_36_1340 : (List.range 100).all (fun i=>quotCertificate199 36 98744335955 (6*(i+1340)))=true := by decide
private theorem cert199_36 (d:ℕ)(h0:2040 ≤ d)(h1:d < 8640)(h6:6∣d):quotCertificate199 36 98744335955 d=true := by
  obtain ⟨j,hj⟩:=h6
  rw[hj]
  by_cases H340:j < 440
  · exact cert_block199 36 98744335955 340 100 j (by omega) (by omega) qc199_36_340
  by_cases H440:j < 540
  · exact cert_block199 36 98744335955 440 100 j (by omega) (by omega) qc199_36_440
  by_cases H540:j < 640
  · exact cert_block199 36 98744335955 540 100 j (by omega) (by omega) qc199_36_540
  by_cases H640:j < 740
  · exact cert_block199 36 98744335955 640 100 j (by omega) (by omega) qc199_36_640
  by_cases H740:j < 840
  · exact cert_block199 36 98744335955 740 100 j (by omega) (by omega) qc199_36_740
  by_cases H840:j < 940
  · exact cert_block199 36 98744335955 840 100 j (by omega) (by omega) qc199_36_840
  by_cases H940:j < 1040
  · exact cert_block199 36 98744335955 940 100 j (by omega) (by omega) qc199_36_940
  by_cases H1040:j < 1140
  · exact cert_block199 36 98744335955 1040 100 j (by omega) (by omega) qc199_36_1040
  by_cases H1140:j < 1240
  · exact cert_block199 36 98744335955 1140 100 j (by omega) (by omega) qc199_36_1140
  by_cases H1240:j < 1340
  · exact cert_block199 36 98744335955 1240 100 j (by omega) (by omega) qc199_36_1240
  exact cert_block199 36 98744335955 1340 100 j (by omega) (by omega) qc199_36_1340
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_38_340 : (List.range 100).all (fun i=>quotCertificate199 38 304902766163 (6*(i+340)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_38_440 : (List.range 100).all (fun i=>quotCertificate199 38 304902766163 (6*(i+440)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_38_540 : (List.range 100).all (fun i=>quotCertificate199 38 304902766163 (6*(i+540)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_38_640 : (List.range 100).all (fun i=>quotCertificate199 38 304902766163 (6*(i+640)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_38_740 : (List.range 100).all (fun i=>quotCertificate199 38 304902766163 (6*(i+740)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_38_840 : (List.range 100).all (fun i=>quotCertificate199 38 304902766163 (6*(i+840)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_38_940 : (List.range 100).all (fun i=>quotCertificate199 38 304902766163 (6*(i+940)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_38_1040 : (List.range 100).all (fun i=>quotCertificate199 38 304902766163 (6*(i+1040)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_38_1140 : (List.range 100).all (fun i=>quotCertificate199 38 304902766163 (6*(i+1140)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_38_1240 : (List.range 100).all (fun i=>quotCertificate199 38 304902766163 (6*(i+1240)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_38_1340 : (List.range 100).all (fun i=>quotCertificate199 38 304902766163 (6*(i+1340)))=true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem qc199_38_1440 : (List.range 80).all (fun i=>quotCertificate199 38 304902766163 (6*(i+1440)))=true := by decide
private theorem cert199_38 (d:ℕ)(h0:2040 ≤ d)(h1:d < 9120)(h6:6∣d):quotCertificate199 38 304902766163 d=true := by
  obtain ⟨j,hj⟩:=h6
  rw[hj]
  by_cases H340:j < 440
  · exact cert_block199 38 304902766163 340 100 j (by omega) (by omega) qc199_38_340
  by_cases H440:j < 540
  · exact cert_block199 38 304902766163 440 100 j (by omega) (by omega) qc199_38_440
  by_cases H540:j < 640
  · exact cert_block199 38 304902766163 540 100 j (by omega) (by omega) qc199_38_540
  by_cases H640:j < 740
  · exact cert_block199 38 304902766163 640 100 j (by omega) (by omega) qc199_38_640
  by_cases H740:j < 840
  · exact cert_block199 38 304902766163 740 100 j (by omega) (by omega) qc199_38_740
  by_cases H840:j < 940
  · exact cert_block199 38 304902766163 840 100 j (by omega) (by omega) qc199_38_840
  by_cases H940:j < 1040
  · exact cert_block199 38 304902766163 940 100 j (by omega) (by omega) qc199_38_940
  by_cases H1040:j < 1140
  · exact cert_block199 38 304902766163 1040 100 j (by omega) (by omega) qc199_38_1040
  by_cases H1140:j < 1240
  · exact cert_block199 38 304902766163 1140 100 j (by omega) (by omega) qc199_38_1140
  by_cases H1240:j < 1340
  · exact cert_block199 38 304902766163 1240 100 j (by omega) (by omega) qc199_38_1240
  by_cases H1340:j < 1440
  · exact cert_block199 38 304902766163 1340 100 j (by omega) (by omega) qc199_38_1340
  exact cert_block199 38 304902766163 1440 80 j (by omega) (by omega) qc199_38_1440

theorem large_gap199 {r p k:ℕ}(hr:4096 ≤ r)(hrPrime:r.Prime)(hpPrime:p.Prime)(hro:Odd r)(hr3:r%3=2)
    (hrp:r < p)(hk:4 ≤ k)(hEven:Even k)
    (hD:p∣gapCarrier194 (p-r))(hDy:2^k∣primCarrier178 r)
    (hCap:2040 ≤ p-r)(h6:6∣p-r):240*k ≤ p-r := by
  by_contra! h
  have hTop:=small_gap_cap199 hr hro hr3 hrp hk hD hDy h
  have hBottom:9 ≤ k:=by omega
  obtain ⟨j,hj⟩:=hEven
  have hj0:5 ≤ j:=by omega
  have hj1:j ≤ 19:=by omega
  interval_cases j
  · have E:k=10:=by omega
    subst k
    have H:=crt_root199 hro hr3 (by decide:0 < 10) (by decide:Odd 595)
      (by decide:595 < 2^10) hDy (by decide:2^10∣primCarrier178 595)
      (by decide:595 ≡ 1619 [MOD 2^10]) (by decide:1619%3=2)
    exact quotient_exclusion199 hr hrPrime hpPrime hrp (by decide:0 < 10) (by decide:Odd 1619)
      (by decide:1619%3=2) (by decide:1619 < 3*2^10) H hD h6
      (cert199_10 _ hCap h h6)
  · have E:k=12:=by omega
    subst k
    have H:=crt_root199 hro hr3 (by decide:0 < 12) (by decide:Odd 3667)
      (by decide:3667 < 2^12) hDy (by decide:2^12∣primCarrier178 3667)
      (by decide:3667 ≡ 7763 [MOD 2^12]) (by decide:7763%3=2)
    exact quotient_exclusion199 hr hrPrime hpPrime hrp (by decide:0 < 12) (by decide:Odd 7763)
      (by decide:7763%3=2) (by decide:7763 < 3*2^12) H hD h6
      (cert199_12 _ hCap h h6)
  · have E:k=14:=by omega
    subst k
    have H:=crt_root199 hro hr3 (by decide:0 < 14) (by decide:Odd 15955)
      (by decide:15955 < 2^14) hDy (by decide:2^14∣primCarrier178 15955)
      (by decide:15955 ≡ 32339 [MOD 2^14]) (by decide:32339%3=2)
    exact quotient_exclusion199 hr hrPrime hpPrime hrp (by decide:0 < 14) (by decide:Odd 32339)
      (by decide:32339%3=2) (by decide:32339 < 3*2^14) H hD h6
      (cert199_14 _ hCap h h6)
  · have E:k=16:=by omega
    subst k
    have H:=crt_root199 hro hr3 (by decide:0 < 16) (by decide:Odd 65107)
      (by decide:65107 < 2^16) hDy (by decide:2^16∣primCarrier178 65107)
      (by decide:65107 ≡ 130643 [MOD 2^16]) (by decide:130643%3=2)
    exact quotient_exclusion199 hr hrPrime hpPrime hrp (by decide:0 < 16) (by decide:Odd 130643)
      (by decide:130643%3=2) (by decide:130643 < 3*2^16) H hD h6
      (cert199_16 _ hCap h h6)
  · have E:k=18:=by omega
    subst k
    have H:=crt_root199 hro hr3 (by decide:0 < 18) (by decide:Odd 196179)
      (by decide:196179 < 2^18) hDy (by decide:2^18∣primCarrier178 196179)
      (by decide:196179 ≡ 720467 [MOD 2^18]) (by decide:720467%3=2)
    exact quotient_exclusion199 hr hrPrime hpPrime hrp (by decide:0 < 18) (by decide:Odd 720467)
      (by decide:720467%3=2) (by decide:720467 < 3*2^18) H hD h6
      (cert199_18 _ hCap h h6)
  · have E:k=20:=by omega
    subst k
    have H:=crt_root199 hro hr3 (by decide:0 < 20) (by decide:Odd 982611)
      (by decide:982611 < 2^20) hDy (by decide:2^20∣primCarrier178 982611)
      (by decide:982611 ≡ 3079763 [MOD 2^20]) (by decide:3079763%3=2)
    exact quotient_exclusion199 hr hrPrime hpPrime hrp (by decide:0 < 20) (by decide:Odd 3079763)
      (by decide:3079763%3=2) (by decide:3079763 < 3*2^20) H hD h6
      (cert199_20 _ hCap h h6)
  · have E:k=22:=by omega
    subst k
    have H:=crt_root199 hro hr3 (by decide:0 < 22) (by decide:Odd 2031187)
      (by decide:2031187 < 2^22) hDy (by decide:2^22∣primCarrier178 2031187)
      (by decide:2031187 ≡ 6225491 [MOD 2^22]) (by decide:6225491%3=2)
    exact quotient_exclusion199 hr hrPrime hpPrime hrp (by decide:0 < 22) (by decide:Odd 6225491)
      (by decide:6225491%3=2) (by decide:6225491 < 3*2^22) H hD h6
      (cert199_22 _ hCap h h6)
  · have E:k=24:=by omega
    subst k
    have H:=crt_root199 hro hr3 (by decide:0 < 24) (by decide:Odd 10419795)
      (by decide:10419795 < 2^24) hDy (by decide:2^24∣primCarrier178 10419795)
      (by decide:10419795 ≡ 43974227 [MOD 2^24]) (by decide:43974227%3=2)
    exact quotient_exclusion199 hr hrPrime hpPrime hrp (by decide:0 < 24) (by decide:Odd 43974227)
      (by decide:43974227%3=2) (by decide:43974227 < 3*2^24) H hD h6
      (cert199_24 _ hCap h h6)
  · have E:k=26:=by omega
    subst k
    have H:=crt_root199 hro hr3 (by decide:0 < 26) (by decide:Odd 27197011)
      (by decide:27197011 < 2^26) hDy (by decide:2^26∣primCarrier178 27197011)
      (by decide:27197011 ≡ 94305875 [MOD 2^26]) (by decide:94305875%3=2)
    exact quotient_exclusion199 hr hrPrime hpPrime hrp (by decide:0 < 26) (by decide:Odd 94305875)
      (by decide:94305875%3=2) (by decide:94305875 < 3*2^26) H hD h6
      (cert199_26 _ hCap h h6)
  · have E:k=28:=by omega
    subst k
    have H:=crt_root199 hro hr3 (by decide:0 < 28) (by decide:Odd 228523603)
      (by decide:228523603 < 2^28) hDy (by decide:2^28∣primCarrier178 228523603)
      (by decide:228523603 ≡ 496959059 [MOD 2^28]) (by decide:496959059%3=2)
    exact quotient_exclusion199 hr hrPrime hpPrime hrp (by decide:0 < 28) (by decide:Odd 496959059)
      (by decide:496959059%3=2) (by decide:496959059 < 3*2^28) H hD h6
      (cert199_28 _ hCap h h6)
  · have E:k=30:=by omega
    subst k
    have H:=crt_root199 hro hr3 (by decide:0 < 30) (by decide:Odd 1033829971)
      (by decide:1033829971 < 2^30) hDy (by decide:2^30∣primCarrier178 1033829971)
      (by decide:1033829971 ≡ 2107571795 [MOD 2^30]) (by decide:2107571795%3=2)
    exact quotient_exclusion199 hr hrPrime hpPrime hrp (by decide:0 < 30) (by decide:Odd 2107571795)
      (by decide:2107571795%3=2) (by decide:2107571795 < 3*2^30) H hD h6
      (cert199_30 _ hCap h h6)
  · have E:k=32:=by omega
    subst k
    have H:=crt_root199 hro hr3 (by decide:0 < 32) (by decide:Odd 4255055443)
      (by decide:4255055443 < 2^32) hDy (by decide:2^32∣primCarrier178 4255055443)
      (by decide:4255055443 ≡ 8550022739 [MOD 2^32]) (by decide:8550022739%3=2)
    exact quotient_exclusion199 hr hrPrime hpPrime hrp (by decide:0 < 32) (by decide:Odd 8550022739)
      (by decide:8550022739%3=2) (by decide:8550022739 < 3*2^32) H hD h6
      (cert199_32 _ hCap h h6)
  · have E:k=34:=by omega
    subst k
    have H:=crt_root199 hro hr3 (by decide:0 < 34) (by decide:Odd 12844990035)
      (by decide:12844990035 < 2^34) hDy (by decide:2^34∣primCarrier178 12844990035)
      (by decide:12844990035 ≡ 47204728403 [MOD 2^34]) (by decide:47204728403%3=2)
    exact quotient_exclusion199 hr hrPrime hpPrime hrp (by decide:0 < 34) (by decide:Odd 47204728403)
      (by decide:47204728403%3=2) (by decide:47204728403 < 3*2^34) H hD h6
      (cert199_34 _ hCap h h6)
  · have E:k=36:=by omega
    subst k
    have H:=crt_root199 hro hr3 (by decide:0 < 36) (by decide:Odd 30024859219)
      (by decide:30024859219 < 2^36) hDy (by decide:2^36∣primCarrier178 30024859219)
      (by decide:30024859219 ≡ 98744335955 [MOD 2^36]) (by decide:98744335955%3=2)
    exact quotient_exclusion199 hr hrPrime hpPrime hrp (by decide:0 < 36) (by decide:Odd 98744335955)
      (by decide:98744335955%3=2) (by decide:98744335955 < 3*2^36) H hD h6
      (cert199_36 _ hCap h h6)
  · have E:k=38:=by omega
    subst k
    have H:=crt_root199 hro hr3 (by decide:0 < 38) (by decide:Odd 30024859219)
      (by decide:30024859219 < 2^38) hDy (by decide:2^38∣primCarrier178 30024859219)
      (by decide:30024859219 ≡ 304902766163 [MOD 2^38]) (by decide:304902766163%3=2)
    exact quotient_exclusion199 hr hrPrime hpPrime hrp (by decide:0 < 38) (by decide:Odd 304902766163)
      (by decide:304902766163%3=2) (by decide:304902766163 < 3*2^38) H hD h6
      (cert199_38 _ hCap h h6)


/-- Rational comparison for the hyperbola and exact cubic quotient.
The constants are independent of support size or the primes. -/
private theorem quotient_ratio202 {r p d B a b c e : ℕ}
    (hr:0 < r)(hB:0 < B)(ha:0 < a)(hc:0 < c)
    (hP:a*p ≤ b*r)
    (hL:5*d*r*(r-1) < 6*p*(p-1)*B)
    (hCoef:6*c*b^2*r ≤ 5*e*a^2*(r-1)) :
    c*d < e*B := by
  have hP2:=Nat.pow_le_pow_left hP 2
  simp only [mul_pow] at hP2
  have hSq:p*(p-1) ≤ p^2 := by
    simpa [pow_two] using Nat.mul_le_mul_left p (Nat.sub_le p 1)
  have hSq2:=Nat.mul_le_mul_left (a^2) hSq
  have hSq3:a^2*(p*(p-1)) ≤ b^2*r^2 := by omega
  have hScale:=Nat.mul_lt_mul_of_pos_left hL (Nat.mul_pos hc (pow_pos ha 2))
  have hUp:=Nat.mul_le_mul_left (6*c*B) hSq3
  by_contra! h
  have hDn:=Nat.mul_le_mul_left (5*a^2*r*(r-1)) h
  have hCoef2:=Nat.mul_le_mul_right (B*r) hCoef
  nlinarith only[hScale,hUp,hDn,hCoef2]

private def QuotientHeight202 (r p q k B:ℕ):Prop :=
    B < p-r ∧ p-r < 6*B ∧ 750 < B ∧ 40*k < B ∧
      (100*B ≤ r → 4*(p-r) < 5*B) ∧
      r < 2*B^3 ∧ p < 2*B^3 ∧ q < 4*B^5 ∧
      2^k < 32*B^12

/-- Joint finite height in the quotient B of the cubic moment. Unlike
a bound on a fixed gap or fixed support count, this bounds BOTH
repeated lower primes and the upper repeated base from B alone. -/
theorem carrier_height202 {r p q k B:ℕ}
    (hr:4096 ≤ r)(hrp:r < p)(hpq:p < q)(hB:0 < B)
    (hBM:B*(p*q)=Pair78.carrier152 r)
    (hLow:r*(p-1) < (p-r)*q)
    (hHigh:5*(p-r)*q < 6*r*(p-1))
    (hGap:2040 ≤ p-r)(hK:240*k ≤ p-r)
    (hD:p∣Pair78.gapCarrier194 (p-r))
    (hDy:2^k∣Pair78.primCarrier178 r):
    QuotientHeight202 r p q k B := by
  let d:=p-r
  let F:=Pair78.carrier152 r
  have hd:0 < d:=by dsimp[d];omega
  have hEq:p=r+d:=by dsimp[d];omega
  have hr0:0 < r:=by omega
  have hp0:0 < p:=by omega
  have hFhi:F < r^3:=(Pair78.carrier_bound158 hr).2
  have hFlo:r^2*(r-1) < F:=by dsimp[F,Pair78.carrier152];omega
  change B*(p*q)=F at hBM
  change r*(p-1)<d*q at hLow
  change 5*d*q<6*r*(p-1) at hHigh
  have L:=Nat.mul_lt_mul_of_pos_left hLow (Nat.mul_pos hB hp0)
  have U:=Nat.mul_lt_mul_of_pos_left hHigh (Nat.mul_pos hB hp0)
  have hLo:r*p*(p-1)*B < d*F := by
    rw[←hBM]
    nlinarith only[L]
  have hHi:5*d*F < 6*r*p*(p-1)*B := by
    rw[←hBM]
    nlinarith only[U]
  have hPbig:r^2 ≤ p*(p-1) := by
    have H:=Nat.mul_le_mul hrp.le (show r ≤ p-1 by omega)
    simpa [pow_two] using H
  have hPu:=Nat.mul_le_mul_left (r*B) hPbig
  have hFu:=Nat.mul_lt_mul_of_pos_left hFhi hd
  have hBd:B < d := by
    by_contra! H
    have E:=Nat.mul_le_mul_left (r^3) H
    nlinarith only[hLo,hPu,hFu,E]
  have hFl:=Nat.mul_lt_mul_of_pos_left hFlo (show 0 < 5*d by omega)
  have hNL:r*(5*d*r*(r-1)) < r*(6*p*(p-1)*B) := by
    nlinarith only[hHi,hFl]
  have hL:5*d*r*(r-1) < 6*p*(p-1)*B := by
    exact Nat.lt_of_mul_lt_mul_left hNL
  have hD6:5*d < 6*r := by
    by_contra! H
    have E:=Nat.mul_le_mul_right q H
    have J:=Nat.mul_le_mul_left (6*r) (show p-1 ≤ q by omega)
    nlinarith only[hHigh,E,J]
  have hP11:5*p ≤ 11*r:=by omega
  have hDcap:d < 6*B:=by
    simpa using (quotient_ratio202 (e:=6) hr0 hB (by decide:0 < 5) (by decide:0 < 1)
      hP11 hL (by omega))
  change 2040 ≤ d at hGap
  change 240*k ≤ d at hK
  have hB750:750 < B:=by
    have H:=Nat.mul_le_mul_right (2040:ℕ) hD6.le
    have J:=Nat.mul_le_mul_right (5*r) (show (2448:ℕ) ≤ r by omega)
    have hRd:2040*d ≤ r^2:=by nlinarith only[H,J]
    have hPoly:(r^2-2040*d)*(d-2040)+2040*p^2=d*(r+2040)^2:=by
      rw[hEq]
      zify[hRd,hGap]
      ring
    have hSimple:2040*p^2 ≤ d*(r+2040)^2:=by omega
    have hR2:2*(r+2040) ≤ 3*r:=by nlinarith only[hr]
    have hSq:=Nat.pow_le_pow_left hR2 2
    norm_num [mul_pow] at hSq
    have hS:=Nat.mul_le_mul_left d hSq
    have hSP:8160*p^2 ≤ 9*d*r^2:=by nlinarith only[hS,hSimple]
    by_contra! h
    have hPS:p*(p-1) ≤ p^2:=by
      simpa [pow_two] using Nat.mul_le_mul_left p (Nat.sub_le p 1)
    have hU:=Nat.mul_le_mul hPS h
    have hBig:=Nat.mul_lt_mul_of_pos_left hL (by decide:0 < (8160:ℕ))
    have hLim:=Nat.mul_le_mul_left 4500 hSP
    have hCoef:40500*r ≤ 40800*(r-1):=by omega
    have hBad:=Nat.mul_le_mul_right (d*r) hCoef
    nlinarith only[hU,hBig,hLim,hBad]
  have hB340:340 < B:=by omega
  have hBk:40*k < B:=by omega
  have hBetter:100*B ≤ r → 4*d < 5*B:=by
    intro hR
    have hP53:50*p ≤ 53*r:=by omega
    have hD3:2*d < 3*B:=quotient_ratio202 hr0 hB
      (by decide:0 < 50) (by decide:0 < 2) hP53 hL (by omega)
    have hP203:200*p ≤ 203*r:=by omega
    exact quotient_ratio202 hr0 hB (by decide:0 < 200) (by decide:0 < 4)
      hP203 hL (by omega)
  have hPheight:p < 2*B^3:=by
    by_cases hR:100*B ≤ r
    · have hD54:=hBetter hR
      change p∣Pair78.gapCarrier194 d at hD
      have hPos:0 < Pair78.gapCarrier194 d:=by
        unfold Pair78.gapCarrier194
        have I:1 ≤ d^3:=by simpa using Nat.pow_le_pow_left hd 3
        have J:1 ≤ d^2:=by simpa using Nat.pow_le_pow_left hd 2
        omega
      have hP:=Nat.le_of_dvd hPos hD
      have hG:Pair78.gapCarrier194 d < (d+2)^3:=by
        unfold Pair78.gapCarrier194
        have H:6 ≤ d^3+d^2+6*d:=by nlinarith only[hd,Nat.zero_le (d^3),Nat.zero_le (d^2)]
        zify[H]
        nlinarith
      have hSmall:1000*(d+2) ≤ 1256*B:=by omega
      have hPow:=Nat.pow_le_pow_left hSmall 3
      norm_num [mul_pow] at hPow
      nlinarith only[hPow,hG,hP,Nat.zero_le (B^3)]
    · have h106:p < 106*B:=by omega
      have H:53 ≤ B^2:=by
        have E:=Nat.pow_le_pow_left (show 8 ≤ B by omega) 2
        norm_num at E
        omega
      have J:=Nat.mul_le_mul_right (2*B) H
      nlinarith only[h106,J]
  have hRheight:=hrp.trans hPheight
  have hQprod:r*(B*q) ≤ F:=by
    have J:=Nat.mul_le_mul_right (B*q) hrp.le
    rw[←hBM]
    nlinarith only[J]
  have hQh:r*(B*q)<r*r^2:=by nlinarith only[hQprod,hFhi]
  have hQ2:B*q < r^2:=Nat.lt_of_mul_lt_mul_left hQh
  have hR2:=Nat.pow_lt_pow_left hRheight (by decide:2≠0)
  have hQ5:B*q < B*(4*B^5):=by nlinarith only[hQ2,hR2]
  have hQheight:=Nat.lt_of_mul_lt_mul_left hQ5
  have hR4:=Nat.pow_lt_pow_left hRheight (by decide:4≠0)
  norm_num [mul_pow,←pow_mul] at hR4
  have hPrim:=prim_bound196 hr
  change Pair78.primCarrier178 r < 2*r^4 at hPrim
  have hPrim0:0 < Pair78.primCarrier178 r:=by unfold Pair78.primCarrier178;omega
  have hDyBound:=Nat.le_of_dvd hPrim0 hDy
  have hKheight:2^k < 32*B^12:=by nlinarith only[hDyBound,hPrim,hR4]
  exact ⟨hBd,hDcap,hB750,hBk,hBetter,hRheight,hPheight,hQheight,hKheight⟩

end OMA.Cert195


namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R93
open scoped BigOperators ArithmeticFunction.sigma
open ArithmeticFunction

private def DepthSector178 (u r j d:ℕ):Prop :=
  j=1 ∧ d=1 ∧ 4096 ≤ r ∧ ∃ p q m:ℕ,
    p.Prime ∧ q.Prime ∧ r < p ∧ p < q ∧ m≠0 ∧
    p.Coprime m ∧ q.Coprime m ∧ u=p^2*q^2*m ∧
    (∀ t∈m.primeFactors,m.factorization t=1)

private def GapBundle202 (r p q k:ℕ):Prop :=
  340*k ≤ r ∧ 2040 ≤ p-r ∧ 240*k ≤ p-r ∧ 120*k ≤ p-r ∧ 60*k ≤ p-r ∧
      r*(p-1) < (p-r)*q ∧ 17*(p*q-r*(p+q-1))^2 < ((p-r)*q)^2 ∧
      3*(p-r)*q < 4*r*(p-1) ∧ 45*k*q < r*(r-1)+60*k*r ∧
      25*(p*q-r*(p+q-1))^2 < ((p-r)*q)^2 ∧ 4*(p-r)*q < 5*r*(p-1) ∧
      36*(p*q-r*(p+q-1))^2 < ((p-r)*q)^2 ∧ 5*(p-r)*q < 6*r*(p-1)

def H1 : Prop :=
  ∀ u r s j d : ℕ, Odd u → 1 < u →
    r.Prime → s.Prime → r≠s → r%4=3 → s%8=3 →
    1 ≤ j → d%4=1 → u+6=r^(2*j)*s^d →
    (u+6).totient=u.totient+12 → σ 1 (u+6)=σ 1 u+4 →
    3 ≤ (u.primeFactors.filter fun q=>Odd (u.factorization q)).card →
    ¬DepthSector178 u r j d → False

def H2 : Prop :=
  ∀ u r s j d : ℕ, Odd u → 1 < u →
    r.Prime → s.Prime → r≠s → r%4=3 → s%8=3 →
    1 ≤ j → d%4=1 → u+6=r^(2*j)*s^d →
    (u+6).totient=u.totient+12 → σ 1 (u+6)=σ 1 u+4 →
    3 ≤ (u.primeFactors.filter fun q=>Odd (u.factorization q)).card →
    DepthSector178 u r j d →
    (∃ p q m B:ℕ,p.Prime ∧ q.Prime ∧ r < p ∧ p < q ∧ 1 < m ∧
      p.Coprime m ∧ q.Coprime m ∧ u=p^2*q^2*m ∧
      (∀ t∈m.primeFactors,m.factorization t=1) ∧
      0 < B ∧ B < r ∧ B*(p*q)=Pair78.carrier152 r ∧ r%3=2 ∧ p%3=2 ∧ q%3=2 ∧
      (∀ t∈m.primeFactors,t%3=1) ∧ Even m.primeFactors.card ∧ 4 ≤ m.primeFactors.card ∧
      Pair78.TernaryRules178 r p q m B ∧ Pair78.CubicRules178 r p q m B ∧ Pair78.PrimitiveRules179 r p q m ∧
      Pair78.LinearTail181 m.primeFactors ((r-1)*(p*q)) (Pair78.beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (Pair78.gamma154 r p q) (Pair78.sigmaCarrier154 r) ∧
      Pair78.NormalTail181 m.primeFactors ((r-1)*(p*q)) (Pair78.beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (Pair78.gamma154 r p q) (Pair78.sigmaCarrier154 r) ∧
      Pair78.ReflectedTail182 m.primeFactors ((r-1)*(p*q)) (Pair78.beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (Pair78.gamma154 r p q) (Pair78.sigmaCarrier154 r) ∧
      Pair78.MixedRules184 r p q m ∧
      Pair78.DepthRules185 r p q m ∧ Pair78.BalanceRules187 r p q m ∧ Pair78.SupportRules190 u r p q m ∧ Pair78.DefectRules192 u r m ∧ Pair78.TailRules193 r p q m ∧ Pair78.CubicDefectRules193 r p q m ∧
      GapBundle202 r p q m.primeFactors.card ∧
      OMA.Cert195.QuotientHeight202 r p q m.primeFactors.card B) → False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1.H2 := by
  intro outside inside u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc
  by_cases h:DepthSector178 u r j d
  · have H:=h
    obtain ⟨hj1,hd1,hR,p,q,m,hp,hq,hrp,hpq,hm0,hcp,hcq,hU,he⟩:=H
    have hCard:=Pair78.cofactor_card156 hp.pos hq.pos hm0 hU hc
    have hm8:=Pair78.cofactor_size158 hm0 he hCard
    have hm:1 < m:=by omega
    have hab':u+6=r^2*s:=by simpa[hj1,hd1] using hab
    obtain ⟨B,hB,hBr,hBM,hR3,hP3,hQ3,hT,hEven,h4,hRules,hCubic⟩:=Pair78.ternary_refine178 hr hs hrs hp hq hrp hpq hR hm he hCard hcp hcq hU hab' hphi hsig
    have hPrim:=Pair78.primitive_rules179 r p q m B (by omega) hp.pos hq.pos hCard hR3 hBM hRules hCubic
    obtain ⟨hLinear,hNormal⟩:=Pair78.sector_linear181 hr hs hrs hp hq hrp hpq hR hm he hcp hcq hU hab' hphi hsig hBM hBr
    have hReflect:=Pair78.sector_reflect182 hr hs hrs hp hq hrp hpq hR hm he hcp hcq hU hab' hphi hsig hBM hBr
    have hMixed:=Pair78.mixed_rules184 hr hs hrs hp hq hrp hpq hR hu hm he hcp hcq hU hab' hphi hsig hBM h4
    have hDepth:=Pair78.depth_rules185 hr hs hrs hp hq hrp hpq hR hr4 hs8 hu hm he hcp hcq hU hab' hphi hsig hBM h4 hEven
    have hBalance:=Pair78.balance_rules187 hr hp hq hrp hpq hR hs8 hu hm he hU hab' h4 hDepth hMixed
    obtain ⟨hP,hS⟩ := Pair78.moments154 hr hs hrs hp hq hpq.ne hcp hcq hU hab' hphi hsig hBM
    have hSupport := Pair78.support_rules190 hr hR hp hq hrp hpq hm0 he hcp hcq hB hBr hBM hU hP hS
    have hDefect := Pair78.defect_rules192 hR hp hq hrp hpq hm0 hcp hcq hU he hSupport.1 hCard hBM hP hS
    have hDy : 2^m.primeFactors.card∣Pair78.primCarrier178 r := by
      obtain ⟨_,_,_,_,_,_,_,hD,_,_⟩ := hMixed
      exact hD
    have hTail:=Pair78.tail_rules193 hR hp hq hrp hpq hm0 hcp hcq hU he hBM hP hS hDy
    have hCubicDefect:=Pair78.cubic_defect_rules193 hR hp hq hrp hpq hm0 hcp hcq hU he h4 hDefect.1 hr4 hR3 hP3 hQ3 hBr hBM hP hS hDy
    have hR16 : r%16=3 := by
      obtain ⟨_,_,_,_,_,_,_,_,h16,_⟩ := hMixed
      exact h16
    have hr48:r%48=35:=by omega
    have hrOdd:=hr.odd_of_ne_two (by omega)
    have hpOdd:=hp.odd_of_ne_two (by omega)
    have h6:6∣p-r:=by
      have R:=Nat.odd_iff.mp hrOdd
      have P:=Nat.odd_iff.mp hpOdd
      omega
    have hDvd:=Pair78.gap_carrier_dvd194 (show 1 ≤ r by omega) hrp hBM
    have hCard340:=OMA.Cert195.support_card_340196 hR hrOdd hDy
    obtain ⟨_,_,_,_,hLow,_,_⟩ := Pair78.broad_carrier158 hr hs hrs hR hp hq hrp hpq hm hcp hcq hU hab' hphi hsig
    have hGap2040:=OMA.Cert195.gap_2040197 hR hr hrp hp hpq hq hQ3 h4 hr48 h6 hDy hDvd hBM hLow
    have hGap60:=OMA.Cert195.sixty_gap197 hR hrOdd hrp h4 hDvd hDy hGap2040
    have hGap240:=OMA.Cert195.large_gap199 hR hr hp hrOdd hR3 hrp h4 hEven hDvd hDy hGap2040 h6
    have hGap120:120*m.primeFactors.card ≤ p-r:=by omega
    have hSlope:=Pair78.gap_slope196 hR hrp hpq hCubicDefect.1 hCubicDefect.2.2.2.1
    have hWin:=Pair78.thin_window196 (show 0 < r by omega) hrp hpq h4 hGap60 hCard340 hLow hSlope
    have hWin2:=Pair78.thin_window198 (show 0 < r by omega) hrp hpq h4 hGap120 hCard340 hLow hSlope
    have hWin3:=Pair78.thin_window199 (show 0 < r by omega) hrp hpq h4 hGap240 hCard340 hLow hSlope
    have hHeight:=OMA.Cert195.carrier_height202 hR hrp hpq hB hBM hWin.1 hWin3.2 hGap2040 hGap240 hDvd hDy
    exact inside u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc h
      ⟨p,q,m,B,hp,hq,hrp,hpq,hm,hcp,hcq,hU,he,hB,hBr,hBM,hR3,hP3,hQ3,hT,hEven,h4,hRules,hCubic,hPrim,hLinear,hNormal,hReflect,hMixed,hDepth,hBalance,hSupport,hDefect,hTail,hCubicDefect,⟨hCard340,hGap2040,hGap240,hGap120,hGap60,hWin.1,hWin.2.1,hWin.2.2.1,hWin.2.2.2,hWin2.1,hWin2.2,hWin3⟩,hHeight⟩
  · exact outside u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc h

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R93
