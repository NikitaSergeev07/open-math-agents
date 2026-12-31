import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1
/-
Exact elimination of any two missing squarefree cofactor primes in the large ordered two-square sector of A056777. Credit: @para1lel PR #355576, @eruannaarte PR #400643 for the
overlapping two-square shape and residue bounds. Prior local carrier and
dyadic-support lemmas are rederived here, not claimed as new. The new argument uses the two moment equations to eliminate the two deleted primes, giving a positive determinant, exact sum and product, a square discriminant and uniqueness for every pair deletion. New: three omitted primes >=3 yield two exact symmetric moment identities and a strictly positive constant resultant. The last-pair determinant, a quadratic in the first omitted prime, divides that resultant. For each divisor at most two first-prime candidates exist (then the last pair is determined by the earlier certificate). The three strictly ordered positive complementary determinants also multiply to the resultant divided by e*c exactly, with strict cubic bounds for the extreme factors; this is a fixed product-based sieve rather than three independent divisor tests. The exact gcd of the linear content is removed from each determinant, giving primitive slope congruences, pairwise gcd gap divisibility, and a joint pair/triple Vandermonde divisibility at the reduced resultant. A common factor of the product coefficients is automatically squared in the linear content, so the upper base r removes at least r^4 from the resultant. Exact upper-prime content: the upper base r never divides lower u or its totient, so for each missing prime the linear content has r-adic exponent exactly two, the determinant and its gcd content exactly one, and the primitive determinant is coprime to r. Also (Q-U)/(r*g) is an r-unit, and the reduced resultant R0 has exactly the r-adic valuation of c; since its primitive divisors avoid r, at least an additional r³ can be removed from R0 (total r⁷). New: exact prime support of the triple resultant and common linear content at every selected prefix prime, including the two repeated primes p,q. Nonzero quadratic residue tests at all prefix primes not dividing the sigma carrier filter complementary determinant candidates. Exactly (k−3)/2 distinct residue classes survive the prime sieve; for p and q the Chinese remainder count is the product of those counts. At selected primes dividing g, the second valuation reduces to a unique affine residue because d/k is a unit. If k² divides g, the exact content and reduced resultant have valuations as above, and at least k⁶ can be stripped from the raw resultant. The original large-support and carrier gcd prerequisites are rederived from R190, not claimed as new. New: exact J valuation two for every selected prime dividing g, including the first-power case. The exact quotient power test shifts valuation by four; a shared factor k always strips from R0 without losing any of the three primitive determinants, even if a primitive divisor still carries k. An extra prime factor in any of e,c,L(x),L(y),L(z) permits stripping k² jointly. The exact iff test characterizes every common removable exponent, not merely one or two. Arbitrarily weighted distinct-prime factors combine into one common quotient, with the converse proved. The maximal common removable factor for any normalized triple is a scaled gcd of its complementary pair products divided by J². The maximal common content is now subject to a stronger joint gap certificate: the scaled gcd of complementary products, multiplied by the gcd of all three root differences, divides their Vandermonde product. Thus J² times the maximal removable factor times the actual gap gcd divides the scaled Vandermonde, improving the earlier condition J² alone. R231: two distinct ordered triples with the same prefix moments must interlace in increasing product order: smaller and largest roots increase and the middle decreases. Equal products force identical ordered triples. The normalized totient moment is strictly coordinatewise increasing, excluding componentwise comparable completions. All candidate product differences satisfy joint predecessor and successor lattice divisibility, with arbitrary common moduli on the corresponding factors; this applies to 216 and 8 for primes congruent to 1 mod 6, giving actual lower bounds on the positive product difference after scaling by the residual moments B and C. For such triples the least-root gap shrinks by at least 12 and therefore a first gap of 6 or 12 precludes a larger product with the same prefix; the largest root increases by at least 6. An exact example with six distinct primes shows generic uniqueness cannot be claimed without extra congruence restrictions. No finite global cutoff or full proof is claimed.
R235: exact combined CRT residue and quadratic selected-prefix lower bound on the joint period. The loss of modulus from the nonprimitive coefficients and their common part divides gcd(known product,C) times the fixed cross residual D B+A C, not a product of the three separate crude losses. At most four primes above r divide C. This gives recovery whenever the complement is at most the square of a carrier-free prefix, or for arbitrary prefixes when 24*r^2 times the complement is below the squared prefix. For a threshold-ordered prefix with j selected and n omitted primes, n+3≤2j suffices unconditionally; in the carrier-free case n≤2j suffices. Thus the largest ceil(card(S)/3)+1 selected primes reconstruct the rest.
Source: https://oeis.org/A056777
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

private theorem prod_pos174 (S:Finset ℕ)(h:∀ t∈S,2≤t):
    0<pProd174 S ∧ 0<pMinus174 S ∧ 0<pPlus174 S ∧
    pMinus174 S≤pProd174 S ∧ pProd174 S≤pPlus174 S:=by
  unfold pProd174 pMinus174 pPlus174
  exact ⟨Finset.prod_pos (fun t ht=>by have:=h t ht;omega),
    Finset.prod_pos (fun t ht=>by have:=h t ht;omega),
    Finset.prod_pos (fun t ht=>by omega),
    Finset.prod_le_prod' (fun t _=>Nat.sub_le t 1),
    Finset.prod_le_prod' (fun t _=>by omega)⟩

private theorem prod_erase174 (S:Finset ℕ)(t:ℕ)(ht:t∈S):
    pProd174 S=t*pProd174 (S.erase t) ∧
    pMinus174 S=(t-1)*pMinus174 (S.erase t) ∧
    pPlus174 S=(t+1)*pPlus174 (S.erase t):=by
  have hn:t∉S.erase t:=Finset.notMem_erase t S
  have he:insert t (S.erase t)=S:=Finset.insert_erase ht
  constructor
  · nth_rw 1 [←he]; simp[pProd174,Finset.prod_insert hn]
  constructor
  · nth_rw 1 [←he]; simp[pMinus174,Finset.prod_insert hn]
  · nth_rw 1 [←he]; simp[pPlus174,Finset.prod_insert hn]

private theorem prod_strict174 (S:Finset ℕ)(h:∀ t∈S,2≤t)(hn:S.Nonempty):
    pMinus174 S<pProd174 S ∧ pProd174 S<pPlus174 S:=by
  obtain ⟨t,ht⟩:=hn
  have ht2:=h t ht
  obtain ⟨hP,hM,hS,hMP,hPS⟩:=prod_pos174 (S.erase t) (fun v hv=>h v (Finset.mem_of_mem_erase hv))
  obtain ⟨hEP,hEM,hES⟩:=prod_erase174 S t ht
  constructor
  · rw[hEM,hEP]
    exact (Nat.mul_le_mul_left (t-1) hMP).trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hP)
  · rw[hEP,hES]
    exact (Nat.mul_lt_mul_of_pos_right (show t<t+1 by omega) hP).trans_le (Nat.mul_le_mul_left (t+1) hPS)

/-- No proper prefix of a solution can already cross the totient
threshold: otherwise the positive final residual is at least β. -/
theorem prefix_phi174 (S:Finset ℕ)(A β B M F:ℕ)
    (h:∀ t∈S,2≤t)(hn:S.Nonempty)(hF:0<F)(hB:B<β)
    (hEq:A*M*pProd174 S=β*F*pMinus174 S+B):
    A*M<β*F:=by
  have hStrict: pMinus174 S < pProd174 S:=(prod_strict174 S h hn).1
  by_contra! hCross
  have I:=Nat.mul_le_mul_right (pProd174 S) hCross
  have J:=Nat.mul_le_mul_left (β*F) (show pMinus174 S+1≤pProd174 S by omega)
  have K:β≤β*F:=by simpa using Nat.mul_le_mul_left β (show 1≤F by omega)
  nlinarith only[hEq,I,J,K,hB]

/-- Opposite-sign saturation for the divisor-sum moment is also
impossible at every proper prefix. -/
theorem prefix_sigma174 (S:Finset ℕ)(D γ C M G:ℕ)
    (h:∀ t∈S,2≤t)(hn:S.Nonempty)(hG:0<G)(hC:C<γ)
    (hEq:γ*G*pPlus174 S=D*M*pProd174 S+C):
    γ*G < D*M:=by
  have hStrict:pProd174 S<pPlus174 S:=(prod_strict174 S h hn).2
  by_contra! hCross
  have I:=Nat.mul_le_mul_right (pProd174 S) hCross
  have J:=Nat.mul_le_mul_left (γ*G) (show pProd174 S+1≤pPlus174 S by omega)
  have K:γ≤γ*G:=by simpa using Nat.mul_le_mul_left γ (show 1≤G by omega)
  nlinarith only[hEq,I,J,K,hC]

/-- Eliminate both unknown primes at once. The determinant is forced positive,
    and its divisibility conditions together determine their sum and product. -/
theorem pair_tail175 (a b d g B C x y : ℕ)
    (hx : 2 ≤ x) (hy : x < y) (ha : a < b) (hd : g < d)
    (hB : B < b) (hC : C < g)
    (hPhi : a*(x*y) = b*((x-1)*(y-1))+B)
    (hSig : g*((x+1)*(y+1)) = d*(x*y)+C) :
    2*b*g < b*d+g*a ∧
    (b*d+g*a-2*b*g)*(x*y)+b*C = 2*b*g+g*B ∧
    (b*d+g*a-2*b*g)*(x+y) = (d-g)*(b+B)+(b-a)*(g-C) ∧
    ((d-g)*(b+B)+(b-a)*(g-C))^2 =
      ((b*d+g*a-2*b*g)*(y-x))^2+4*(b*d+g*a-2*b*g)*(2*b*g+g*B-b*C) := by
  have hy2 : 2 ≤ y := by omega
  have hp : b*(x+y)+a*(x*y) = b*(x*y)+b+B := by
    have hx1 : 1 ≤ x := by omega
    have hy1 : 1 ≤ y := by omega
    zify [hx1,hy1] at hPhi ⊢
    linear_combination hPhi
  have hs : g*(x*y)+g*(x+y)+g = d*(x*y)+C := by
    nlinarith only[hSig]
  have he : (b*d+g*a)*(x*y)+b*C = 2*b*g*(x*y)+2*b*g+g*B := by
    linear_combination g*hp - b*hs
  have hb : 0 < b := by omega
  have hg : 0 < g := by omega
  have hcg : b*C < b*g := Nat.mul_lt_mul_of_pos_left hC hb
  have hdet : 2*b*g < b*d+g*a := by
    by_contra! h
    have H := Nat.mul_le_mul_right (x*y) h
    have I : 0 < b*g := Nat.mul_pos hb hg
    nlinarith only[H,he,hcg,I]
  have hPN : (b*d+g*a-2*b*g)*(x*y)+b*C = 2*b*g+g*B := by
    zify [hdet.le] at he ⊢
    linear_combination he
  have hSN : (b*d+g*a-2*b*g)*(x+y) = (d-g)*(b+B)+(b-a)*(g-C) := by
    zify [hdet.le,hd.le,ha.le,hC.le] at hp hs ⊢
    linear_combination ((d:ℤ)-g)*hp - ((b:ℤ)-a)*hs
  have hCnum : b*C ≤ 2*b*g+g*B := by omega
  refine ⟨hdet,hPN,hSN,?_⟩
  rw[←hSN]
  have hPN' : 2*b*g+g*B-b*C = (b*d+g*a-2*b*g)*(x*y) := by omega
  rw[hPN']
  zify [hy.le]
  ring

/-- Consequently the ordered last two factors, if they exist, are unique. -/
theorem pair_unique175 (L P T x y v w : ℕ) (hL : 0 < L)
    (hxy : x < y) (hvw : v < w)
    (hp : L*(x*y)=P) (hq : L*(v*w)=P)
    (hs : L*(x+y)=T) (ht : L*(v+w)=T) : x=v ∧ y=w := by
  have hpr : x*y=v*w := Nat.eq_of_mul_eq_mul_left hL (hp.trans hq.symm)
  have hsu : x+y=v+w := Nat.eq_of_mul_eq_mul_left hL (hs.trans ht.symm)
  have hfac : (x:ℤ)-(v:ℤ)=0 ∨ (x:ℤ)-(w:ℤ)=0 := by
    have H : ((x:ℤ)-(v:ℤ))*((x:ℤ)-(w:ℤ))=0 := by
      zify at hpr hsu
      linear_combination (x:ℤ)*hsu - hpr
    exact mul_eq_zero.mp H
  rcases hfac with h|h <;> omega

/-- The nonzero determinant makes these two linear equations equivalent to
    the two original moments, not just necessary tests. -/
theorem pair_converse175 (a b d g B C x y : ℕ)
    (hx : 2≤x) (hy : 2≤y) (ha : a<b) (hd : g<d) (hC : C<g)
    (hdet : 2*b*g<b*d+g*a)
    (hPN : (b*d+g*a-2*b*g)*(x*y)+b*C=2*b*g+g*B)
    (hSN : (b*d+g*a-2*b*g)*(x+y)=(d-g)*(b+B)+(b-a)*(g-C)) :
    a*(x*y)=b*((x-1)*(y-1))+B ∧
    g*((x+1)*(y+1))=d*(x*y)+C := by
  have hL : (0:ℤ)<(b:ℤ)*d+g*a-2*b*g := by
    zify at hdet
    linarith only[hdet]
  have hx1:1≤x:=by omega
  have hy1:1≤y:=by omega
  have hdetle:=hdet.le
  have hale:=ha.le
  have hdle:=hd.le
  have hCle:=hC.le
  zify [hdetle,hale,hdle,hCle,hx1,hy1] at hPN hSN ⊢
  constructor
  · have hh : ((b:ℤ)*d+g*a-2*b*g)*((a:ℤ)*(x*y)-(b:ℤ)*((x-1)*(y-1))-B)=0 := by
      linear_combination ((a:ℤ)-b)*hPN+(b:ℤ)*hSN
    have H:=(mul_eq_zero.mp hh).resolve_left (ne_of_gt hL)
    linear_combination H
  · have hh : ((b:ℤ)*d+g*a-2*b*g)*((g:ℤ)*((x+1)*(y+1))-(d:ℤ)*(x*y)-C)=0 := by
      linear_combination ((g:ℤ)-d)*hPN+(g:ℤ)*hSN
    have H:=(mul_eq_zero.mp hh).resolve_left (ne_of_gt hL)
    linear_combination H

/-- The two-prime elimination certificate for every choice of deleted pair. -/
private def TailRules175 (S:Finset ℕ)(A β B D γ C:ℕ):Prop :=
  ∀ (U:Finset ℕ) (x y:ℕ),U⊆S → x<y → S\U={x,y} →
    let a:=A*pProd174 U
    let b:=β*pMinus174 U
    let d:=D*pProd174 U
    let g:=γ*pPlus174 U
    let L:=b*d+g*a-2*b*g
    let P:=2*b*g+g*B-b*C
    let T:=(d-g)*(b+B)+(b-a)*(g-C)
    0<L ∧ L*(x*y)=P ∧ L*(x+y)=T ∧
      T^2=(L*(y-x))^2+4*L*P ∧
      ∀ v w:ℕ,v<w → L*(v*w)=P → L*(v+w)=T → x=v ∧ y=w

theorem tail_rules175 (S:Finset ℕ)(A β B D γ C:ℕ)
    (h:∀ v∈S,2 ≤ v)(_hB:0 < B)(hBβ:B < β)(_hC0:0 < C)(hC:C < γ)
    (hPhi:A*pProd174 S=β*pMinus174 S+B)
    (hSig:γ*pPlus174 S=D*pProd174 S+C):
    TailRules175 S A β B D γ C:=by
  intro U x y hU hxy hPair
  dsimp only
  let V:=S\U
  have hUnion:U∪V=S:=Finset.union_sdiff_of_subset hU
  have hDis:Disjoint U V:=Finset.disjoint_sdiff
  have hxV:x∈V:=by change x∈S\U;rw[hPair];simp
  have hyV:y∈V:=by change y∈S\U;rw[hPair];simp
  have hV:V.Nonempty:=⟨x,hxV⟩
  have hU2:∀ v∈U,2 ≤ v:=fun v hv=>h v (hU hv)
  have hV2:∀ v∈V,2 ≤ v:=fun v hv=>h v ((Finset.mem_sdiff.mp hv).1)
  obtain ⟨hP,hF,hG,_,_⟩:=prod_pos174 U hU2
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
  have hPhi':A*pProd174 U*pProd174 V=β*pMinus174 U*pMinus174 V+B:=by
    rw[hProd,hMinus] at hPhi
    nlinarith only[hPhi]
  have hSig':γ*pPlus174 U*pPlus174 V=D*pProd174 U*pProd174 V+C:=by
    rw[hProd,hPlus] at hSig
    nlinarith only[hSig]
  have ha:=prefix_phi174 V A β B _ _ hV2 hV hF hBβ hPhi'
  have hd:=prefix_sigma174 V D γ C _ _ hV2 hV hG hC hSig'
  have hB':B<β*pMinus174 U:=hBβ.trans_le (by simpa using Nat.mul_le_mul_left β hF)
  have hC':C<γ*pPlus174 U:=hC.trans_le (by simpa using Nat.mul_le_mul_left γ hG)
  have hx:=hV2 x hxV
  change V={x,y} at hPair
  rw[hPair] at hPhi' hSig'
  simp only[pProd174,pMinus174,pPlus174,Finset.prod_insert (by simpa using hxy.ne : x∉({y}:Finset ℕ)),Finset.prod_singleton] at hPhi' hSig'
  obtain ⟨hL,hPN,hSN,hDisc⟩:=pair_tail175 _ _ _ _ B C x y hx hxy ha hd hB' hC' hPhi' hSig'
  have hLpos:0<β*pMinus174 U*(D*pProd174 U)+γ*pPlus174 U*(A*pProd174 U)-2*(β*pMinus174 U)*(γ*pPlus174 U):=by omega
  have hPN' : (β*pMinus174 U*(D*pProd174 U)+γ*pPlus174 U*(A*pProd174 U)-2*(β*pMinus174 U)*(γ*pPlus174 U))*(x*y) =
      2*(β*pMinus174 U)*(γ*pPlus174 U)+(γ*pPlus174 U)*B-(β*pMinus174 U)*C := by omega
  exact ⟨hLpos,hPN',hSN,hDisc,fun v w hvw hp hs=>pair_unique175 _ _ _ x y v w hLpos hxy hvw hPN' hp hSN hs⟩

/-- For any triple satisfying the two exact symmetric moment identities,
the positive determinant strictly increases across its three actual
factors. In particular these yield distinct positive resultant divisors. -/
theorem triple_det_strict205 (e h c w v x y z : ℤ)
    (hc : 0 < c) (hw : w < c) (hv : -c < v) (hx : 3 ≤ x)
    (hxy : x < y) (hyz : y < z)
    (hSum : c*(x+y+z)=e*(x*y*z)+w)
    (hPair : c*(x*y+x*z+y*z)=h*(x*y*z)+v) :
    e*x^2-h*x+c < e*y^2-h*y+c ∧
    e*y^2-h*y+c < e*z^2-h*z+c := by
  have hP : 0 < x*y*z := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have bound (X Y : ℤ) (hX : 3 ≤ X) (hY : 3 ≤ Y)
      (hE : (e*(X+Y)-h)*(x*y*z)=c*(X^2+X*Y+Y^2)-w*(X+Y)+v) :
      0 < e*(X+Y)-h := by
    have H1 : X ≤ X^2 := by nlinarith only[mul_nonneg (show 0≤X by omega) (show 0≤X-1 by omega)]
    have H2 : Y ≤ Y^2 := by nlinarith only[mul_nonneg (show 0≤Y by omega) (show 0≤Y-1 by omega)]
    have H3 : 2 ≤ X*Y := by
      have J := mul_le_mul (show (3:ℤ) ≤ X by omega) (show (3:ℤ) ≤ Y by omega)
        (by omega) (by omega)
      norm_num at J
      omega
    have H : X+Y+2 ≤ X^2+X*Y+Y^2 := by linarith only[H1,H2,H3]
    have J := mul_le_mul_of_nonneg_left H hc.le
    have K := mul_le_mul_of_nonneg_right hw.le (show 0≤X+Y by omega)
    have hPos : 0 < (e*(X+Y)-h)*(x*y*z) := by
      nlinarith only [J,K,hv,hc,hE]
    by_contra! hBad
    have M := mul_nonpos_of_nonpos_of_nonneg hBad hP.le
    linarith only[M,hPos]
  have EXY : (e*(x+y)-h)*(x*y*z)=c*(x^2+x*y+y^2)-w*(x+y)+v := by
    linear_combination -(x+y)*hSum+hPair
  have EYZ : (e*(y+z)-h)*(x*y*z)=c*(y^2+y*z+z^2)-w*(y+z)+v := by
    linear_combination -(y+z)*hSum+hPair
  have h1 := mul_pos (sub_pos.mpr hxy) (bound x y hx (by omega) EXY)
  have h2 := mul_pos (sub_pos.mpr hyz) (bound y z (by omega) (by omega) EYZ)
  exact ⟨by nlinarith only[h1],by nlinarith only[h2]⟩

/-- The three complementary determinants multiply to a fixed value.
This exact product strengthens their individual divisibility: the
normalised resultant is partitioned into three strictly ordered factors. -/
private theorem triple_product207 (e h c t v x y z : ℤ)
    (hc : 0 < c)
    (hSum : c*(x+y+z)=e*(x*y*z)-t)
    (hPair : c*(x*y+x*z+y*z)=h*(x*y*z)+v) :
    e*(c^2-e*v)^2-h*(c^2-e*v)*(e*t+c*h)+c*(e*t+c*h)^2 =
      e*c*(e*x^2-h*x+c)*(e*y^2-h*y+c)*(e*z^2-h*z+c) := by
  let P := x*y*z
  let l := (e*x^2-h*x+c)*(e*y^2-h*y+c)*(e*z^2-h*z+c)
  let G := c^4-2*c^2*e*v+c^2*h*t+c*e*t^2+c*h^2*v+e^2*v^2+e*h*t*v
  have E : c^2*l =
      c^5+c^2*e*(c*(x+y+z))^2-c^3*h*(c*(x+y+z))+
      c*e^2*(c*(x*y+x*z+y*z))^2-c*e*h*(c*(x+y+z))*(c*(x*y+x*z+y*z))+
      c^2*e^3*P^2-c*e^2*h*(c*(x*y+x*z+y*z))*P+
      c*(c*(x+y+z))*P*(-2*c*e^2+e*h^2)+
      c*(c*(x*y+x*z+y*z))*(-2*c^2*e+c*h^2)+c^2*P*(3*c*e*h-h^3) := by
    dsimp [l,P]
    ring
  rw [hSum,hPair] at E
  have E2 : c*(c*l-G)=0 := by
    dsimp [G]
    change c^2*l = _ at E
    linear_combination E
  have E3 : c*l=G := sub_eq_zero.mp ((mul_eq_zero.mp E2).resolve_left hc.ne')
  calc
    _ = e*G := by dsimp [G];ring
    _ = e*(c*l) := by rw [E3]
    _ = _ := by dsimp [l];ring

/-- Cancel the exact gcd of a determinant and the common linear
content. The remaining determinant divides the primitive linear
value and the reduced resultant, and is coprime to its slope. -/
private theorem normalize_factor209 (e h c U Q J u q X : ℤ)
    (hJ : 0 < J) (hU : U=J*u) (hQ : Q=J*q)
    (hcop : Int.gcd u q=1)
    (hL : 0 < e*X^2-h*X+c)
    (hLin : (e*X^2-h*X+c) ∣ U*X-Q) :
    ∃ d l : ℤ, d=(Int.gcd (e*X^2-h*X+c) J : ℤ) ∧
      0 < d ∧ 0 < l ∧ e*X^2-h*X+c=d*l ∧
      l ∣ u*X-q ∧ l ∣ e*q^2-h*q*u+c*u^2 ∧ IsCoprime l u := by
  let L:=e*X^2-h*X+c
  change 0 < L at hL
  change L ∣ U*X-Q at hLin
  have hdN : 0 < Int.gcd L J := Int.gcd_pos_of_ne_zero_left J hL.ne'
  obtain ⟨l,j,hcop',hLD,hJD⟩:=Int.exists_gcd_one hdN
  let D:ℤ:=Int.gcd L J
  have hD : 0 < D := by dsimp [D];exact_mod_cast hdN
  have hLE : L=D*l := by simpa [D,mul_comm] using hLD
  have hJE : J=D*j := by simpa [D,mul_comm] using hJD
  have hl : 0 < l := by
    by_contra! h
    have H := mul_nonpos_of_nonneg_of_nonpos hD.le h
    omega
  obtain ⟨w,hw⟩ := hLin
  have E : D*(j*(u*X-q)-l*w)=0 := by
    rw [hU,hQ,hLE,hJE] at hw
    linear_combination hw
  have E' : j*(u*X-q)=l*w := sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left hD.ne')
  have hdiv : l∣u*X-q := Int.dvd_of_dvd_mul_right_of_gcd_one ⟨w,E'⟩ hcop'
  obtain ⟨k,hk⟩ := hdiv
  have hR : e*q^2-h*q*u+c*u^2=u^2*L-(u*X-q)*(e*(u*X+q)-h*u) := by
    dsimp [L];ring
  have hRd : l ∣ e*q^2-h*q*u+c*u^2 := by
    refine ⟨u^2*D-k*(e*(u*X+q)-h*u),?_⟩
    rw [hR,hLE,hk]
    ring
  obtain ⟨a,b,hab⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hCopL : IsCoprime l u := by
    refine ⟨-b*k,a+b*X,?_⟩
    linear_combination hab+b*hk
  exact ⟨D,l,rfl,hD,hl,hLE,⟨k,hk⟩,hRd,hCopL⟩

/-- Two reduced determinants have common divisor only in the
difference of the associated roots. -/
private theorem normalized_gap209 (u q x y l m : ℤ)
    (hL : l∣u*x-q) (hM : m∣u*y-q) (hcop : IsCoprime l u) :
    (Int.gcd l m : ℤ) ∣ y-x := by
  let d:ℤ:=Int.gcd l m
  have hdL : d∣l := Int.gcd_dvd_left _ _
  have hdM : d∣m := Int.gcd_dvd_right _ _
  have hx := hdL.trans hL
  have hy := hdM.trans hM
  have hDiff : d∣u*(y-x) := by
    have E : u*(y-x)=(u*y-q)-(u*x-q) := by ring
    rw [E]
    exact dvd_sub hy hx
  obtain ⟨a,b,hab⟩:=hcop
  obtain ⟨k,hk⟩:=hdL
  have hC : IsCoprime d u := by
    refine ⟨a*k,b,?_⟩
    rw [hk] at hab
    linear_combination hab
  exact hC.dvd_of_dvd_mul_left hDiff

/-- The order-two Vandermonde identity gives a joint product
restriction even before the third determinant is selected. -/
private theorem normalized_pair209 (u q R x y l m : ℤ)
    (hL : l∣u*x-q) (hM : m∣u*y-q) (hLR : l∣R) (hMR : m∣R)
    (hl : IsCoprime l u) (hm : IsCoprime m u) :
    l*m ∣ R*(y-x) := by
  obtain ⟨a,ha⟩:=hLR
  obtain ⟨b,hb⟩:=hMR
  obtain ⟨i,hi⟩:=hL
  obtain ⟨j,hj⟩:=hM
  have E1 : R*(u*y-q)=(l*m)*(a*j) := by rw [ha,hj];ring
  have E2 : R*(u*x-q)=(l*m)*(b*i) := by rw [hb,hi];ring
  have E : u*(R*(y-x))=R*(u*y-q)-R*(u*x-q) := by ring
  have hd : l*m∣u*(R*(y-x)) := by
    refine ⟨a*j-b*i,?_⟩
    rw [E,E1,E2]
    ring
  exact (hl.mul_left hm).dvd_of_dvd_mul_left hd

/-- A Vandermonde divisibility certificate. Each of three rows
(R, ux-q, (ux-q)^2) carries its own integer divisor. Its determinant
is R*u^3 times the Vandermonde product of the three roots, and the
primitive slope can be cancelled because it is coprime to each
row divisor. -/
private theorem normalized_vandermonde209 (u q R x y z l m n : ℤ)
    (hL : l∣u*x-q) (hM : m∣u*y-q) (hN : n∣u*z-q)
    (hLR : l∣R) (hMR : m∣R) (hNR : n∣R)
    (hl : IsCoprime l u) (hm : IsCoprime m u) (hn : IsCoprime n u) :
    l*m*n ∣ R*(y-x)*(z-x)*(z-y) := by
  let X:=u*x-q
  let Y:=u*y-q
  let Z:=u*z-q
  change l∣X at hL
  change m∣Y at hM
  change n∣Z at hN
  obtain ⟨a,ha⟩:=hLR
  obtain ⟨b,hb⟩:=hMR
  obtain ⟨c,hc⟩:=hNR
  obtain ⟨i,hi⟩:=hL
  obtain ⟨j,hj⟩:=hM
  obtain ⟨k,hk⟩:=hN
  have E1 : R*Y*Z^2=(l*m*n)*(a*j*k^2*n) := by rw [ha,hj,hk];ring
  have E2 : R*Z*Y^2=(l*m*n)*(a*k*j^2*m) := by rw [ha,hk,hj];ring
  have E3 : X*R*Z^2=(l*m*n)*(i*b*k^2*n) := by rw [hi,hb,hk];ring
  have E4 : X*R*Y^2=(l*m*n)*(i*c*j^2*m) := by rw [hi,hc,hj];ring
  have E5 : X^2*R*Z=(l*m*n)*(i^2*b*k*l) := by rw [hi,hb,hk];ring
  have E6 : X^2*R*Y=(l*m*n)*(i^2*c*j*l) := by rw [hi,hc,hj];ring
  have E : u^3*(R*(y-x)*(z-x)*(z-y)) =
      R*Y*Z^2-R*Z*Y^2-X*R*Z^2+X*R*Y^2+X^2*R*Z-X^2*R*Y := by
    dsimp [X,Y,Z];ring
  have hd : l*m*n ∣ u^3*(R*(y-x)*(z-x)*(z-y)) := by
    refine ⟨a*j*k^2*n-a*k*j^2*m-i*b*k^2*n+i*c*j^2*m+i^2*b*k*l-i^2*c*j*l,?_⟩
    rw [E,E1,E2,E3,E4,E5,E6]
    ring
  exact (((hl.mul_left hm).mul_left hn).pow_right (n:=3)).dvd_of_dvd_mul_left hd

/-- Unified primitive resultant certificate on an ordered triple.
The content J is determined exactly by U,Q. After taking
dX=gcd(L(X),J), the remainder lX has invertible slope modulo lX,
divides the reduced resultant, and has common divisor with lY only
in the gap Y-X. The joint Vandermonde divisibility also retains an
exact consequence for J² itself. -/
private def PrimitiveTriple209 (e h c U Q R x y z : ℤ) : Prop :=
  ∃ J u q R0 dx dy dz lx ly lz : ℤ,
    J=(Int.gcd U Q : ℤ) ∧ 0 < J ∧ 0 < u ∧ u < q ∧ U=J*u ∧ Q=J*q ∧ Int.gcd u q=1 ∧
    R0=e*q^2-h*q*u+c*u^2 ∧ 0 < R0 ∧ R=J^2*R0 ∧
    dx=(Int.gcd (e*x^2-h*x+c) J : ℤ) ∧
    dy=(Int.gcd (e*y^2-h*y+c) J : ℤ) ∧
    dz=(Int.gcd (e*z^2-h*z+c) J : ℤ) ∧
    e*x^2-h*x+c=dx*lx ∧ e*y^2-h*y+c=dy*ly ∧ e*z^2-h*z+c=dz*lz ∧
    0 < lx ∧ 0 < ly ∧ 0 < lz ∧
    lx∣u*x-q ∧ ly∣u*y-q ∧ lz∣u*z-q ∧ lx∣R0 ∧ ly∣R0 ∧ lz∣R0 ∧
    IsCoprime lx u ∧ IsCoprime ly u ∧ IsCoprime lz u ∧
    (Int.gcd lx ly : ℤ) ∣ y-x ∧ (Int.gcd lx lz : ℤ) ∣ z-x ∧
    (Int.gcd ly lz : ℤ) ∣ z-y ∧
    lx*ly ∣ R0*(y-x) ∧ lx*lz ∣ R0*(z-x) ∧ ly*lz ∣ R0*(z-y) ∧
    lx*ly*lz ∣ R0*(y-x)*(z-x)*(z-y) ∧
    J^2 ∣ e*c*dx*dy*dz*(y-x)*(z-x)*(z-y)

private theorem primitive_triple209 (e h c U Q R x y z : ℤ)
    (hU : 0 < U) (hQU : U < Q) (hR : 0 < R)
    (hRE : R=e*Q^2-h*Q*U+c*U^2)
    (hx : 0 < e*x^2-h*x+c) (hy : 0 < e*y^2-h*y+c) (hz : 0 < e*z^2-h*z+c)
    (hX : (e*x^2-h*x+c)∣U*x-Q) (hY : (e*y^2-h*y+c)∣U*y-Q)
    (hZ : (e*z^2-h*z+c)∣U*z-Q)
    (hProd : R=e*c*(e*x^2-h*x+c)*(e*y^2-h*y+c)*(e*z^2-h*z+c)) :
    PrimitiveTriple209 e h c U Q R x y z := by
  let J:ℤ:=Int.gcd U Q
  have hJN : 0 < Int.gcd U Q:=Int.gcd_pos_of_ne_zero_left Q hU.ne'
  have hJ : 0 < J := by dsimp [J];exact_mod_cast hJN
  obtain ⟨u,q,hcop,hUE,hQE⟩:=Int.exists_gcd_one hJN
  have hUE' : U=J*u := by simpa [J,mul_comm] using hUE
  have hQE' : Q=J*q := by simpa [J,mul_comm] using hQE
  have hu : 0 < u := by
    by_contra! H
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hJ.le H)) (hUE' ▸ hU)
  have huq : u < q := by
    by_contra! H
    have H' := mul_le_mul_of_nonneg_left H hJ.le
    linarith only [H',hUE',hQE',hQU]
  let R0:=e*q^2-h*q*u+c*u^2
  have hRJ : R=J^2*R0 := by
    rw [hRE,hUE',hQE']
    dsimp [R0]
    ring
  have hR0 : 0 < R0 := by
    by_contra! H
    have H' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg J) H
    linarith only [H',hRJ,hR]
  obtain ⟨dx,lx,hdx,hdx0,hlx,hxE,hxL,hxR,hxC⟩:=
    normalize_factor209 e h c U Q J u q x hJ hUE' hQE' hcop hx hX
  obtain ⟨dy,ly,hdy,hdy0,hly,hyE,hyL,hyR,hyC⟩:=
    normalize_factor209 e h c U Q J u q y hJ hUE' hQE' hcop hy hY
  obtain ⟨dz,lz,hdz,hdz0,hlz,hzE,hzL,hzR,hzC⟩:=
    normalize_factor209 e h c U Q J u q z hJ hUE' hQE' hcop hz hZ
  have hV := normalized_vandermonde209 u q R0 x y z lx ly lz hxL hyL hzL hxR hyR hzR hxC hyC hzC
  have hJV : J^2 ∣ e*c*dx*dy*dz*(y-x)*(z-x)*(z-y) := by
    obtain ⟨k,hk⟩:=hV
    have hP : J^2*R0=e*c*dx*dy*dz*(lx*ly*lz) := by
      rw [hxE,hyE,hzE] at hProd
      linear_combination hProd-hRJ
    have E : R0*(e*c*dx*dy*dz*(y-x)*(z-x)*(z-y)-J^2*k)=0 := by
      linear_combination (e*c*dx*dy*dz)*hk-k*hP
    have E' := sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left hR0.ne')
    exact ⟨k,E'⟩
  exact ⟨J,u,q,R0,dx,dy,dz,lx,ly,lz,rfl,hJ,hu,huq,hUE',hQE',hcop,rfl,hR0,hRJ,
    hdx,hdy,hdz,hxE,hyE,hzE,hlx,hly,hlz,hxL,hyL,hzL,hxR,hyR,hzR,hxC,hyC,hzC,
    normalized_gap209 u q x y lx ly hxL hyL hxC,normalized_gap209 u q x z lx lz hxL hzL hxC,
    normalized_gap209 u q y z ly lz hyL hzL hyC,
    normalized_pair209 u q R0 x y lx ly hxL hyL hxR hyR hxC hyC,
    normalized_pair209 u q R0 x z lx lz hxL hzL hxR hzR hxC hzC,
    normalized_pair209 u q R0 y z ly lz hyL hzL hyR hzR hyC hzC,hV,hJV⟩

/-- A common factor of the two product coefficients is automatically
squared in the linear content. It also divides every determinant
content. In the actual two-square branch the upper base r is such
a factor, so the primitive resultant loses at least r^4. -/
private def CommonContent209 (a b d g B C : ℤ) : Prop :=
  let e:=b*d+g*a-2*b*g
  let h:=b*d-g*a
  let c:=2*b*g
  let t:=g*B-b*C
  let v:=b*C+g*B-c
  let U:=e*t+c*h
  let Q:=c^2-e*v
  let J:ℤ:=Int.gcd U Q
  ∀ w : ℤ, w∣b → w∣g →
    w^2∣J ∧ ∀ X : ℤ, w∣(Int.gcd (e*X^2-h*X+c) J : ℤ)

private theorem common_content209 (a b d g B C : ℤ) : CommonContent209 a b d g B C := by
  let e:=b*d+g*a-2*b*g
  let h:=b*d-g*a
  let c:=2*b*g
  let t:=g*B-b*C
  let v:=b*C+g*B-c
  let U:=e*t+c*h
  let Q:=c^2-e*v
  let J:ℤ:=Int.gcd U Q
  change ∀ w : ℤ, w∣b → w∣g →
    w^2∣J ∧ ∀ X : ℤ, w∣(Int.gcd (e*X^2-h*X+c) J : ℤ)
  intro w hb hg
  obtain ⟨b0,hb0⟩:=hb
  obtain ⟨g0,hg0⟩:=hg
  let e0:=b0*d+g0*a-2*w*b0*g0
  let h0:=b0*d-g0*a
  let c0:=2*b0*g0
  let t0:=g0*B-b0*C
  let v0:=b0*C+g0*B-2*w*b0*g0
  have he : e=w*e0 := by dsimp [e,e0];rw [hb0,hg0];ring
  have hh : h=w*h0 := by dsimp [h,h0];rw [hb0,hg0];ring
  have hc : c=w^2*c0 := by dsimp [c,c0];rw [hb0,hg0];ring
  have ht : t=w*t0 := by dsimp [t,t0];rw [hb0,hg0];ring
  have hv : v=w*v0 := by dsimp [v,v0,c];rw [hb0,hg0];ring
  have hU : w^2∣U := by
    refine ⟨e0*t0+w*c0*h0,?_⟩
    dsimp only [U]
    rw [he,ht,hc,hh]
    ring
  have hQ : w^2∣Q := by
    refine ⟨w^2*c0^2-e0*v0,?_⟩
    dsimp only [Q]
    rw [hc,he,hv]
    ring
  have hJ : w^2∣J := Int.dvd_coe_gcd hU hQ
  refine ⟨hJ,fun X=>?_⟩
  have hL : w∣e*X^2-h*X+c := by
    refine ⟨e0*X^2-h0*X+w*c0,?_⟩
    rw [he,hh,hc]
    ring
  have hW : w∣w^2 := by exact ⟨w,by ring⟩
  exact Int.dvd_coe_gcd hL (hW.trans hJ)

/-- For an omitted ordered triple, the determinant of the last pair
is a positive quadratic in its first member. Its value divides a
strictly positive resultant depending only on the prefix coefficients.
The two cubic symmetric moments are also determined by the product. -/
private def TripleCert205 (a b d g B C x y z : ℤ) : Prop :=
  let e := b*d+g*a-2*b*g
  let h := b*d-g*a
  let c := 2*b*g
  let t := g*B-b*C
  let v := b*C+g*B-2*b*g
  let U := e*t+c*h
  let Q := c^2-e*v
  let R := e*Q^2-h*Q*U+c*U^2
  let L := e*x^2-h*x+c
  let N := c*x^2+t*x+v
  0 < e ∧ 0 < U ∧ U < Q ∧ 0 < R ∧ 0 < L ∧ L ∣ R ∧ L ∣ U*x-Q ∧
  (e*y^2-h*y+c) ∣ R ∧ (e*z^2-h*z+c) ∣ R ∧
  L < e*y^2-h*y+c ∧ e*y^2-h*y+c < e*z^2-h*z+c ∧
  R=e*c*L*(e*y^2-h*y+c)*(e*z^2-h*z+c) ∧
  e*c*L^3<R ∧ R<e*c*(e*z^2-h*z+c)^3 ∧
  PrimitiveTriple209 e h c U Q R x y z ∧
  CommonContent209 a b d g B C ∧
  L*(y*z)=N ∧
  c*(x+y+z)=e*(x*y*z)+b*C-g*B ∧
  c*(x*y+x*z+y*z)=h*(x*y*z)+v

/-- Elimination of the last three factors. All certificates are
integral, including a nonvanishing resultant, with no numerical
comparison of real roots. The bound x>=3 and strict order make the sigma ratio
strictly less than 2. -/
theorem triple_tail205 (a b d g B C x y z : ℤ)
    (hx : 3 ≤ x) (hxy : x < y) (hyz : y < z)
    (ha0 : 0 < a) (ha : a < b) (hg0 : 0 < g) (hd : g < d)
    (hB0 : 0 < B) (hB : B < b) (hC0 : 0 < C) (hC : C < g)
    (hPhi : a*(x*y*z)=b*((x-1)*(y-1)*(z-1))+B)
    (hSig : g*((x+1)*(y+1)*(z+1))=d*(x*y*z)+C) :
    TripleCert205 a b d g B C x y z := by
  let e := b*d+g*a-2*b*g
  let h := b*d-g*a
  let c := 2*b*g
  let t := g*B-b*C
  let v := b*C+g*B-2*b*g
  let U := e*t+c*h
  let Q := c^2-e*v
  let R := e*Q^2-h*Q*U+c*U^2
  let L := e*x^2-h*x+c
  let N := c*x^2+t*x+v
  change 0 < e ∧ 0 < U ∧ U < Q ∧ 0 < R ∧ 0 < L ∧ L ∣ R ∧ L ∣ U*x-Q ∧
    (e*y^2-h*y+c) ∣ R ∧ (e*z^2-h*z+c) ∣ R ∧
    L < e*y^2-h*y+c ∧ e*y^2-h*y+c < e*z^2-h*z+c ∧
    R=e*c*L*(e*y^2-h*y+c)*(e*z^2-h*z+c) ∧
    e*c*L^3<R ∧ R<e*c*(e*z^2-h*z+c)^3 ∧
    PrimitiveTriple209 e h c U Q R x y z ∧
    CommonContent209 a b d g B C ∧
    L*(y*z)=N ∧ c*(x+y+z)=e*(x*y*z)+b*C-g*B ∧
    c*(x*y+x*z+y*z)=h*(x*y*z)+v
  have hb : 0 < b := by omega
  have hx0 : 0 < x := by omega
  have hy0 : 0 < y := by omega
  have hz0 : 0 < z := by omega
  have hP : 0 < x*y*z := mul_pos (mul_pos hx0 hy0) hz0
  have hYZ : 0 < y*z := mul_pos hy0 hz0
  have hc : 0 < c := by dsimp [c];positivity
  have hBG : 0 < b*g := mul_pos hb hg0
  have hGB0 : 0 < g*B := mul_pos hg0 hB0
  have hGA0 : 0 < g*a := mul_pos hg0 ha0
  have hGB : g*B < b*g := by nlinarith only [mul_lt_mul_of_pos_left hB hg0]
  have hBC : b*C < b*g := mul_lt_mul_of_pos_left hC hb
  have hBC0 : 0 < b*C := mul_pos hb hC0
  have hsum : c*(x+y+z)=e*(x*y*z)+b*C-g*B := by
    dsimp [c,e]
    linear_combination -g*hPhi+b*hSig
  have hpair : c*(x*y+x*z+y*z)=h*(x*y*z)+v := by
    dsimp [c,h,v]
    linear_combination g*hPhi+b*hSig
  have hE : 0 < e := by
    by_contra! H
    have J := mul_nonpos_of_nonpos_of_nonneg H hP.le
    have K : c ≤ c*(x+y+z) := by
      simpa using mul_le_mul_of_nonneg_left (show 1 ≤ x+y+z by omega) hc.le
    have M : b*C < c := by dsimp [c];nlinarith only [hBC,hBG]
    linarith only [hsum,J,K,M,hGB0]
  have hSxy := mul_le_mul (show 3*(x+1) ≤ 4*x by omega)
    (show 4*(y+1) ≤ 5*y by omega) (by omega) (by omega)
  have hSxyz := mul_le_mul hSxy (show 5*(z+1) ≤ 6*z by omega)
    (by omega) (by positivity)
  have hscaled:=mul_le_mul_of_nonneg_left hSxyz hg0.le
  have hd2 : d < 2*g := by
    by_contra! H
    have J := mul_le_mul_of_nonneg_right H hP.le
    have K := mul_pos hg0 hP
    nlinarith only [hscaled,hSig,J,K,hC0]
  have hega : e < g*a := by
    dsimp [e]
    nlinarith only [mul_lt_mul_of_pos_left hd2 hb]
  have heh : e < h := by
    dsimp [e,h]
    nlinarith only [mul_lt_mul_of_pos_left ha hg0]
  have hTlo : -(b*g) < t := by dsimp [t];linarith only [hBC,hGB0]
  have hCT : 0 < c+t := by dsimp [c,t];linarith only [hBC,hGB0,hBG]
  have hCTV : 0 < c+t+v := by dsimp [c,t,v];linarith only [hGB0]
  have hU : 0 < U := by
    have J := mul_lt_mul_of_pos_left hTlo hE
    have K := mul_lt_mul_of_pos_left heh hc
    have F := mul_pos hE hBG
    dsimp [c] at K
    dsimp [U,c]
    nlinarith only [J,K,F]
  have hQU : U < Q := by
    have E : Q-U=4*(b*g)*(g*a)-2*e*(g*B) := by
      dsimp [Q,U,c,h,t,v,e]
      ring
    have J := mul_lt_mul_of_pos_right hega hGB0
    have K := mul_lt_mul_of_pos_left hGB hGA0
    have I := mul_pos hBG hGA0
    nlinarith only [E,J,K,I]
  have hQ : 0 < Q := hU.trans hQU
  have hN : 0 < N := by
    have E : N=(x-1)*(c*(x+1)+t)+(c+t+v) := by dsimp [N];ring
    have K := mul_nonneg hc.le (show 0 ≤ x by omega)
    have J : 0 < c*(x+1)+t := by linarith only [K,hCT]
    have I := mul_nonneg (show 0 ≤ x-1 by omega) J.le
    linarith only [E,I,hCTV]
  have hLN : L*(y*z)=N := by
    dsimp [L,N,e,h,c,t,v]
    linear_combination (g*(x+1))*hPhi - (b*(x-1))*hSig
  have hL : 0 < L := by
    by_contra! H
    have J := mul_nonpos_of_nonpos_of_nonneg H hYZ.le
    linarith only [hLN,hN,J]
  have hLin : U*x-Q=e*N-c*L := by
    dsimp [U,Q,L,N]
    ring
  have hLin' : U*x-Q=(e*(y*z)-c)*L := by
    rw [hLin,←hLN]
    ring
  have hRes : R=U^2*L-(U*x-Q)*(e*(U*x+Q)-h*U) := by
    dsimp [R,L]
    ring
  have hDiv : L ∣ R := by
    refine ⟨U^2-(e*(y*z)-c)*(e*(U*x+Q)-h*U),?_⟩
    rw [hRes,hLin']
    ring
  have hID : e*(c*Q^2+t*Q*U+v*U^2)=c*R := by
    dsimp [R,Q,U]
    ring
  have hScaledPos : 0 < c*Q^2+t*Q*U+v*U^2 := by
    have E : c*Q^2+t*Q*U+v*U^2=(Q-U)*(c*(Q+U)+t*U)+(c+t+v)*U^2 := by ring
    have K : 0 < c*(Q+U)+t*U := by
      have I := mul_pos hc hQ
      have J := mul_pos hCT hU
      nlinarith only [I,J]
    have J := mul_pos (sub_pos.mpr hQU) K
    have I := mul_pos hCTV (pow_pos hU 2)
    linarith only [E,J,I]
  have hR : 0 < R := by
    by_contra! H
    have J := mul_nonpos_of_nonneg_of_nonpos hc.le H
    have I := mul_pos hE hScaledPos
    linarith only [hID,J,I]
  have hXDiv : L ∣ U*x-Q := by
    refine ⟨e*(y*z)-c,?_⟩
    rw [hLin']
    ring
  have div_common (X Y Z : ℤ)
      (hLN' : (e*X^2-h*X+c)*(Y*Z)=c*X^2+t*X+v) :
      (e*X^2-h*X+c) ∣ R := by
    let l := e*X^2-h*X+c
    let n := c*X^2+t*X+v
    change l ∣ R
    change l*(Y*Z)=n at hLN'
    have hlin : U*X-Q=e*n-c*l := by dsimp [U,Q,l,n];ring
    have hs : U*X-Q=(e*(Y*Z)-c)*l := by rw [hlin,←hLN'];ring
    have heq : R=U^2*l-(U*X-Q)*(e*(U*X+Q)-h*U) := by dsimp [R,l];ring
    refine ⟨U^2-(e*(Y*Z)-c)*(e*(U*X+Q)-h*U),?_⟩
    rw [heq,hs]
    ring
  have hYeq : (e*y^2-h*y+c)*(x*z)=c*y^2+t*y+v := by
    dsimp [e,h,c,t,v]
    linear_combination (g*(y+1))*hPhi - (b*(y-1))*hSig
  have hZeq : (e*z^2-h*z+c)*(x*y)=c*z^2+t*z+v := by
    dsimp [e,h,c,t,v]
    linear_combination (g*(z+1))*hPhi - (b*(z-1))*hSig
  have hW : b*C-g*B < c := by dsimp [c];linarith only[hBC,hGB0,hBG]
  have hVL : -c < v := by dsimp [v,c];linarith only[hBC0,hGB0]
  have hSum' : c*(x+y+z)=e*(x*y*z)+(b*C-g*B) := by linarith only[hsum]
  obtain ⟨hOrder1,hOrder2⟩ := triple_det_strict205 e h c (b*C-g*B) v x y z hc hW hVL hx hxy hyz hSum' hpair
  have hSum207 : c*(x+y+z)=e*(x*y*z)-t := by dsimp [t];linarith only[hsum]
  have hProduct : R=e*c*L*(e*y^2-h*y+c)*(e*z^2-h*z+c) := by
    exact triple_product207 e h c t v x y z hc hSum207 hpair
  have linear_div209 (X Y Z : ℤ)
      (hLN' : (e*X^2-h*X+c)*(Y*Z)=c*X^2+t*X+v) :
      (e*X^2-h*X+c) ∣ U*X-Q := by
    refine ⟨e*(Y*Z)-c,?_⟩
    dsimp [U,Q]
    linear_combination -e*hLN'
  have hYLin:=linear_div209 y x z hYeq
  have hZLin:=linear_div209 z x y hZeq
  have hYpos : 0 < e*y^2-h*y+c := hL.trans hOrder1
  have hZpos : 0 < e*z^2-h*z+c := hYpos.trans hOrder2
  have hLower1 := mul_lt_mul_of_pos_left hOrder1 hL
  have hLower2 := mul_lt_mul_of_pos_left (hOrder1.trans hOrder2) (mul_pos hL hL)
  have hLower3 := mul_lt_mul_of_pos_right hLower1 hZpos
  have hLower : L^3 < L*(e*y^2-h*y+c)*(e*z^2-h*z+c) := by
    simpa only [L,pow_succ,pow_zero,one_mul,mul_assoc] using (hLower2.trans hLower3)
  have hUpper1 := mul_lt_mul_of_pos_right (hOrder1.trans hOrder2) hYpos
  have hUpper2 := mul_lt_mul_of_pos_left hOrder2 hZpos
  have hUpper3 := mul_lt_mul_of_pos_right (hUpper1.trans hUpper2) hZpos
  have hUpper : L*(e*y^2-h*y+c)*(e*z^2-h*z+c) < (e*z^2-h*z+c)^3 := by
    simpa only [L,pow_succ,pow_zero,one_mul,mul_assoc] using hUpper3
  have hPrimitive := primitive_triple209 e h c U Q R x y z hU hQU hR rfl hL hYpos hZpos
    hXDiv hYLin hZLin hProduct
  have hLo := mul_lt_mul_of_pos_left hLower (mul_pos hE hc)
  have hHi := mul_lt_mul_of_pos_left hUpper (mul_pos hE hc)
  exact ⟨hE,hU,hQU,hR,hL,hDiv,hXDiv,div_common y x z hYeq,div_common z x y hZeq,
    hOrder1,hOrder2,hProduct,
    by rw [hProduct];simpa only [mul_assoc] using hLo,
    by rw [hProduct];simpa only [mul_assoc] using hHi,
    hPrimitive,common_content209 a b d g B C,hLN,hsum,hpair⟩

/-- For a fixed value of the determinant, at most two possible first
members of the triple survive (their sum is forced by the coefficients). -/
theorem triple_determinant_collision205 (a b d g x w : ℤ)
    (hEq : (b*d+g*a-2*b*g)*x^2-(b*d-g*a)*x+2*b*g =
      (b*d+g*a-2*b*g)*w^2-(b*d-g*a)*w+2*b*g) :
    x=w ∨ (b*d+g*a-2*b*g)*(x+w)=b*d-g*a := by
  have H : (x-w)*((b*d+g*a-2*b*g)*(x+w)-(b*d-g*a))=0 := by
    linear_combination hEq
  rcases mul_eq_zero.mp H with H|H <;> omega

/-- Every deletion of three ordered factors >=3 yields the same
positive resultant construction from its own remaining prefix. -/
private def TripleRules205 (S : Finset ℕ) (A β B D γ C : ℕ) : Prop :=
  ∀ (V : Finset ℕ) (x y z : ℕ), V⊆S → 3 ≤ x → x<y → y<z →
    S\V={x,y,z} →
    TripleCert205 (A*pProd174 V) (β*pMinus174 V) (D*pProd174 V)
      (γ*pPlus174 V) B C x y z

theorem triple_rules205 (S : Finset ℕ) (A β B D γ C : ℕ)
    (h : ∀ t∈S,2 ≤ t) (hA : 0 < A) (hB0 : 0 < B) (hBβ : B < β)
    (hC0 : 0 < C) (hC : C < γ)
    (hPhi : A*pProd174 S=β*pMinus174 S+B)
    (hSig : γ*pPlus174 S=D*pProd174 S+C) :
    TripleRules205 S A β B D γ C := by
  intro V x y z hV hx hxy hyz hTriple
  let W := S\V
  have hUnion : V∪W=S := Finset.union_sdiff_of_subset hV
  have hDis : Disjoint V W := Finset.disjoint_sdiff
  have hxW : x∈W := by change x∈S\V;rw [hTriple];simp
  have hW : W.Nonempty := ⟨x,hxW⟩
  have hV2 : ∀ t∈V,2 ≤ t := fun t ht=>h t (hV ht)
  have hW2 : ∀ t∈W,2 ≤ t := fun t ht=>h t ((Finset.mem_sdiff.mp ht).1)
  obtain ⟨hP,hF,hG,_,_⟩ := prod_pos174 V hV2
  have hProd : pProd174 S=pProd174 V*pProd174 W := by
    calc
      _=pProd174 (V∪W):=congrArg pProd174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hMinus : pMinus174 S=pMinus174 V*pMinus174 W := by
    calc
      _=pMinus174 (V∪W):=congrArg pMinus174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hPlus : pPlus174 S=pPlus174 V*pPlus174 W := by
    calc
      _=pPlus174 (V∪W):=congrArg pPlus174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hPhi' : A*pProd174 V*pProd174 W=β*pMinus174 V*pMinus174 W+B := by
    rw [hProd,hMinus] at hPhi
    nlinarith only [hPhi]
  have hSig' : γ*pPlus174 V*pPlus174 W=D*pProd174 V*pProd174 W+C := by
    rw [hProd,hPlus] at hSig
    nlinarith only [hSig]
  have ha := prefix_phi174 W A β B _ _ hW2 hW hF hBβ hPhi'
  have hd := prefix_sigma174 W D γ C _ _ hW2 hW hG hC hSig'
  have hB' : B < β*pMinus174 V := hBβ.trans_le (by simpa using Nat.mul_le_mul_left β hF)
  have hC' : C < γ*pPlus174 V := hC.trans_le (by simpa using Nat.mul_le_mul_left γ hG)
  have hxny : x≠y := hxy.ne
  have hxnz : x≠z := (hxy.trans hyz).ne
  have hynz : y≠z := hyz.ne
  have hxnot : x∉({y,z}:Finset ℕ) := by simp [hxny,hxnz]
  have hynot : y∉({z}:Finset ℕ) := by simpa using hynz
  change W={x,y,z} at hTriple
  rw [hTriple] at hPhi' hSig'
  simp only [pProd174,pMinus174,pPlus174,Finset.prod_insert hxnot,
    Finset.prod_insert hynot,Finset.prod_singleton] at hPhi' hSig'
  have hXP : 1 ≤ x := by omega
  have hYP : 1 ≤ y := by omega
  have hZP : 1 ≤ z := by omega
  have hPhiN : A*pProd174 V*(x*y*z)=β*pMinus174 V*((x-1)*(y-1)*(z-1))+B := by
    simpa only [pProd174,pMinus174,mul_assoc] using hPhi'
  have hSigN : γ*pPlus174 V*((x+1)*(y+1)*(z+1))=D*pProd174 V*(x*y*z)+C := by
    simpa only [pProd174,pPlus174,mul_assoc] using hSig'
  zify [hXP,hYP,hZP] at hPhiN hSigN
  apply triple_tail205
  · exact_mod_cast hx
  · exact_mod_cast hxy
  · exact_mod_cast hyz
  · exact_mod_cast Nat.mul_pos hA hP
  · exact_mod_cast ha
  · exact_mod_cast Nat.mul_pos (by omega : 0 < γ) hG
  · exact_mod_cast hd
  · exact_mod_cast hB0
  · exact_mod_cast hB'
  · exact_mod_cast hC0
  · exact_mod_cast hC'
  · push_cast
    exact hPhiN
  · push_cast
    exact hSigN

/-- If the quotient of a power of a nonzero base is not divisible by
that base, there is no further power in the original integer. -/
private theorem exact_power211 (r a b : ℤ) (k : ℕ) (hr : r≠0)
    (hE : a=r^k*b) (hNo : ¬r∣b) : ¬r^(k+1)∣a := by
  rintro ⟨j,hj⟩
  rw [pow_succ] at hj
  have E : r^k*(b-r*j)=0 := by linear_combination hj-hE
  exact hNo ⟨j,sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (pow_ne_zero _ hr))⟩

/-- In the actual two-square sector b is exactly once divisible by
the upper prime r, and g is at least twice divisible. When the
remaining coefficients and the omitted prime avoid the indicated
residues, this determines the exact r-adic content of U,Q,J and L. -/
private def BaseContent211 (r : ℕ) (a b1 d g2 B C X : ℤ) : Prop :=
  let w:ℤ:=r
  let b:=w*b1
  let g:=w^2*g2
  let e:=b*d+g*a-2*b*g
  let h:=b*d-g*a
  let c:=2*b*g
  let t:=g*B-b*C
  let v:=b*C+g*B-c
  let U:=e*t+c*h
  let Q:=c^2-e*v
  let J:ℤ:=Int.gcd U Q
  let L:=e*X^2-h*X+c
  let D:ℤ:=Int.gcd L J
  (w∣e ∧ ¬w^2∣e) ∧ (w∣h ∧ ¬w^2∣h) ∧
  (w^2∣U ∧ ¬w^3∣U) ∧ (w^2∣Q ∧ ¬w^3∣Q) ∧
  (w^2∣J ∧ ¬w^3∣J) ∧ (w∣L ∧ ¬w^2∣L) ∧
  (w∣D ∧ ¬w^2∣D) ∧
  (∀ l : ℤ, L=D*l → ¬w∣l) ∧
  (∃ K : ℤ, Q-U=w*g*K ∧ ¬w∣K)

private theorem base_content211 (r : ℕ) (a b1 d g2 B C X : ℤ)
    (hr : r.Prime) (hr3 : 3 < r)
    (hb1 : ¬(r:ℤ)∣b1) (hd : ¬(r:ℤ)∣d)
    (hB : ¬(r:ℤ)∣B) (hC : ¬(r:ℤ)∣C)
    (hX : ¬(r:ℤ)∣X) (hXm : ¬(r:ℤ)∣X-1) :
    BaseContent211 r a b1 d g2 B C X := by
  letI : Fact r.Prime := ⟨hr⟩
  let w:ℤ:=r
  let b:=w*b1
  let g:=w^2*g2
  let e:=b*d+g*a-2*b*g
  let h:=b*d-g*a
  let c:=2*b*g
  let t:=g*B-b*C
  let v:=b*C+g*B-c
  let U:=e*t+c*h
  let Q:=c^2-e*v
  let J:ℤ:=Int.gcd U Q
  let L:=e*X^2-h*X+c
  let D:ℤ:=Int.gcd L J
  change (w∣e ∧ ¬w^2∣e) ∧ (w∣h ∧ ¬w^2∣h) ∧
    (w^2∣U ∧ ¬w^3∣U) ∧ (w^2∣Q ∧ ¬w^3∣Q) ∧
    (w^2∣J ∧ ¬w^3∣J) ∧ (w∣L ∧ ¬w^2∣L) ∧
    (w∣D ∧ ¬w^2∣D) ∧
    (∀ l : ℤ,L=D*l → ¬w∣l) ∧
    (∃ K : ℤ,Q-U=w*g*K ∧ ¬w∣K)
  let e0:=b1*d+w*g2*a-2*w^2*b1*g2
  let h0:=b1*d-w*g2*a
  let c0:=2*w^2*b1*g2
  let t0:=w*g2*B-b1*C
  let v0:=b1*C+w*g2*B-c0
  let U0:=e0*t0+c0*h0
  let Q0:=c0^2-e0*v0
  let L0:=e0*X^2-h0*X+c0
  let K0:=4*b1*g*a-2*e0*B
  have hw : w≠0 := by dsimp [w];exact_mod_cast hr.ne_zero
  have he : e=w*e0 := by dsimp [e,e0,b,g];ring
  have hh : h=w*h0 := by dsimp [h,h0,b,g];ring
  have hc : c=w*c0 := by dsimp [c,c0,b,g];ring
  have ht : t=w*t0 := by dsimp [t,t0,b,g];ring
  have hv : v=w*v0 := by dsimp [v,v0,b,g,c,c0];ring
  have hUE : U=w^2*U0 := by dsimp only [U,U0];rw [he,ht,hc,hh];ring
  have hQE : Q=w^2*Q0 := by dsimp only [Q,Q0];rw [hc,he,hv];ring
  have hLE : L=w*L0 := by dsimp only [L,L0];rw [he,hh,hc];ring
  have hK : Q-U=w*g*K0 := by dsimp [Q,U,c,h,e,t,v,K0,b,g,e0];ring
  have zNonzero (n : ℤ) (hn : ¬(r:ℤ)∣n) : (n:ZMod r)≠0 :=
    fun H=>hn ((ZMod.intCast_zmod_eq_zero_iff_dvd n r).mp H)
  have noDiv (n : ℤ) (hn : (n:ZMod r)≠0) : ¬w∣n :=
    fun H=>hn ((ZMod.intCast_zmod_eq_zero_iff_dvd n r).mpr H)
  have zb:=zNonzero b1 hb1
  have zd:=zNonzero d hd
  have zB:=zNonzero B hB
  have zC:=zNonzero C hC
  have zX:=zNonzero X hX
  have zXm:=zNonzero (X-1) hXm
  push_cast at zXm
  have ze : (e0:ZMod r)=(b1:ZMod r)*(d:ZMod r) := by simp [e0,w]
  have zh : (h0:ZMod r)=(b1:ZMod r)*(d:ZMod r) := by simp [h0,w]
  have zc : (c0:ZMod r)=0 := by simp [c0,w]
  have zt : (t0:ZMod r)=-(b1:ZMod r)*(C:ZMod r) := by simp [t0,w]
  have zv : (v0:ZMod r)=(b1:ZMod r)*(C:ZMod r) := by simp [v0,w,c0]
  have zU : (U0:ZMod r)= -((b1:ZMod r)^2*(d:ZMod r)*(C:ZMod r)) := by
    dsimp only [U0]
    push_cast
    rw [ze,zt,zc,zh]
    ring
  have zQ : (Q0:ZMod r)= -((b1:ZMod r)^2*(d:ZMod r)*(C:ZMod r)) := by
    dsimp only [Q0]
    push_cast
    rw [zc,ze,zv]
    ring
  have zL : (L0:ZMod r)=(b1:ZMod r)*(d:ZMod r)*(X:ZMod r)*((X:ZMod r)-1) := by
    dsimp only [L0]
    push_cast
    rw [ze,zh,zc]
    ring
  have zK : (K0:ZMod r)= -2*(b1:ZMod r)*(d:ZMod r)*(B:ZMod r) := by
    have zg : (g:ZMod r)=0 := by simp [g,w]
    dsimp only [K0]
    push_cast
    rw [ze,zg]
    ring
  have zr2 : (2:ZMod r)≠0 := by
    intro H
    have H' : r∣2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using H)
    have J' := Nat.le_of_dvd (by decide : 0 < 2) H'
    omega
  have hEN := noDiv e0 (by rw [ze];exact mul_ne_zero zb zd)
  have hHN := noDiv h0 (by rw [zh];exact mul_ne_zero zb zd)
  have hUN := noDiv U0 (by rw [zU];exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ zb) zd) zC))
  have hQN := noDiv Q0 (by rw [zQ];exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ zb) zd) zC))
  have hLN := noDiv L0 (by rw [zL];exact mul_ne_zero (mul_ne_zero (mul_ne_zero zb zd) zX) zXm)
  have hKN := noDiv K0 (by rw [zK];exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr zr2) zb) zd) zB)
  have hDVe : w∣e := ⟨e0,he⟩
  have hDVh : w∣h := ⟨h0,hh⟩
  have hDVU : w^2∣U := ⟨U0,hUE⟩
  have hDVQ : w^2∣Q := ⟨Q0,hQE⟩
  have hDVL : w∣L := ⟨L0,hLE⟩
  have hNoE : ¬w^2∣e := by simpa using exact_power211 w e e0 1 hw (by simpa using he) hEN
  have hNoH : ¬w^2∣h := by simpa using exact_power211 w h h0 1 hw (by simpa using hh) hHN
  have hNoU : ¬w^3∣U := exact_power211 w U U0 2 hw hUE hUN
  have hNoQ : ¬w^3∣Q := exact_power211 w Q Q0 2 hw hQE hQN
  have hNoL : ¬w^2∣L := by simpa using exact_power211 w L L0 1 hw (by simpa using hLE) hLN
  have hDVJ : w^2∣J := Int.dvd_coe_gcd hDVU hDVQ
  have hNoJ : ¬w^3∣J := fun H=>hNoU (H.trans (Int.gcd_dvd_left U Q))
  have hwJ : w∣J := (show w∣w^2 by exact ⟨w,by ring⟩).trans hDVJ
  have hDVD : w∣D := Int.dvd_coe_gcd hDVL hwJ
  have hNoD : ¬w^2∣D := fun H=>hNoL (H.trans (Int.gcd_dvd_left L J))
  have hNoQuot (l : ℤ) (hl : L=D*l) : ¬w∣l := by
    intro H
    have h := mul_dvd_mul hDVD H
    rw [←pow_two,←hl] at h
    exact hNoL h
  exact ⟨⟨hDVe,hNoE⟩,⟨hDVh,hNoH⟩,⟨hDVU,hNoU⟩,⟨hDVQ,hNoQ⟩,
    ⟨hDVJ,hNoJ⟩,⟨hDVL,hNoL⟩,⟨hDVD,hNoD⟩,hNoQuot,⟨K0,hK,hKN⟩⟩


/-- A prime-power divisibility test ignores a multiplier which is
coprime to its base prime. -/
private theorem prime_power_cancel211 (r : ℕ) (hr : r.Prime) (a b : ℤ)
    (h : ¬(r:ℤ)∣a) (k : ℕ) :
    (r:ℤ)^k∣a*b ↔ (r:ℤ)^k∣b := by
  have H := Int.gcd_dvd_left (r:ℤ) a
  have hd : Int.gcd (r:ℤ) a ∣ r := by exact_mod_cast H
  have hG : Int.gcd (r:ℤ) a=1 := by
    rcases (Nat.dvd_prime hr).mp hd with E|E
    · exact E
    · have hD := Int.gcd_dvd_right (r:ℤ) a
      rw [E] at hD
      exact (h hD).elim
  have hC : IsCoprime (r:ℤ) a := Int.isCoprime_iff_gcd_eq_one.mpr hG
  exact ⟨hC.pow_left.dvd_of_dvd_mul_left, fun H=>dvd_mul_of_dvd_right H _⟩

private theorem exact_factor_exists211 (r a : ℤ) (k : ℕ)
    (hD : r^k∣a) (hN : ¬r^(k+1)∣a) :
    ∃ b : ℤ, a=r^k*b ∧ ¬r∣b := by
  obtain ⟨b,hb⟩:=hD
  refine ⟨b,hb,?_⟩
  rintro ⟨j,hj⟩
  apply hN
  exact ⟨j,by rw [hb,hj,pow_succ];ring⟩

/-- If a divisor avoids the base prime, arbitrary base powers can be
stripped from a multiple without losing that divisor. -/
private theorem strip_base211 (r : ℕ) (hr : r.Prime) (l R0 : ℤ)
    (hl : ¬(r:ℤ)∣l) (k : ℕ) (hD : l∣(r:ℤ)^k*R0) : l∣R0 := by
  have H := Int.gcd_dvd_left (r:ℤ) l
  have hd : Int.gcd (r:ℤ) l ∣ r := by exact_mod_cast H
  have hG : Int.gcd (r:ℤ) l=1 := by
    rcases (Nat.dvd_prime hr).mp hd with E|E
    · exact E
    · have hD' := Int.gcd_dvd_right (r:ℤ) l
      rw [E] at hD'
      exact (hl hD').elim
  have hC : IsCoprime (r:ℤ) l := Int.isCoprime_iff_gcd_eq_one.mpr hG
  exact hC.symm.pow_right.dvd_of_dvd_mul_left hD

/-- After removal of the exact square content J², the reduced
resultant has precisely the r-adic valuation of the coefficient c.
No upper bound on the valuation of g or c is needed. -/
private def BaseResultant211 (r : ℕ) (a b1 d g2 B C x y z : ℤ) : Prop :=
  let w:ℤ:=r
  let b:=w*b1
  let g:=w^2*g2
  let e:=b*d+g*a-2*b*g
  let h:=b*d-g*a
  let c:=2*b*g
  let t:=g*B-b*C
  let v:=b*C+g*B-c
  let U:=e*t+c*h
  let Q:=c^2-e*v
  let J:ℤ:=Int.gcd U Q
  ∀ R0 : ℤ, J^2*R0=e*c*(e*x^2-h*x+c)*(e*y^2-h*y+c)*(e*z^2-h*z+c) →
    (∀ k : ℕ, w^k∣R0 ↔ w^k∣c) ∧ w^7∣J^2*R0 ∧
    ∃ R1 : ℤ,R0=w^3*R1 ∧ ∀ l : ℤ, ¬w∣l → l∣R0 → l∣R1

private theorem base_resultant211 (r : ℕ) (hr : r.Prime) (a b1 d g2 B C x y z : ℤ)
    (hx : BaseContent211 r a b1 d g2 B C x)
    (hy : BaseContent211 r a b1 d g2 B C y)
    (hz : BaseContent211 r a b1 d g2 B C z) :
    BaseResultant211 r a b1 d g2 B C x y z := by
  letI : Fact r.Prime := ⟨hr⟩
  let w:ℤ:=r
  let b:=w*b1
  let g:=w^2*g2
  let e:=b*d+g*a-2*b*g
  let h:=b*d-g*a
  let c:=2*b*g
  let t:=g*B-b*C
  let v:=b*C+g*B-c
  let U:=e*t+c*h
  let Q:=c^2-e*v
  let J:ℤ:=Int.gcd U Q
  let L (X : ℤ):=e*X^2-h*X+c
  change ∀ R0 : ℤ,J^2*R0=e*c*L x*L y*L z →
    (∀ k:ℕ,w^k∣R0 ↔ w^k∣c) ∧ w^7∣J^2*R0 ∧
      ∃ R1 : ℤ,R0=w^3*R1 ∧ ∀ l : ℤ, ¬w∣l → l∣R0 → l∣R1
  intro R0 hR
  change (w∣e ∧ ¬w^2∣e) ∧ (w∣h ∧ ¬w^2∣h) ∧
    (w^2∣U ∧ ¬w^3∣U) ∧ (w^2∣Q ∧ ¬w^3∣Q) ∧
    (w^2∣J ∧ ¬w^3∣J) ∧ (w∣L x ∧ ¬w^2∣L x) ∧ _ at hx
  have hY : w∣L y ∧ ¬w^2∣L y := hy.2.2.2.2.2.1
  have hZ : w∣L z ∧ ¬w^2∣L z := hz.2.2.2.2.2.1
  obtain ⟨e0,he,heN⟩:=exact_factor_exists211 w e 1 (by simpa using hx.1.1) hx.1.2
  obtain ⟨j0,hJ,hJN⟩:=exact_factor_exists211 w J 2 hx.2.2.2.2.1.1 hx.2.2.2.2.1.2
  obtain ⟨lx,hLX,hLXN⟩:=exact_factor_exists211 w (L x) 1 (by simpa using hx.2.2.2.2.2.1.1) hx.2.2.2.2.2.1.2
  obtain ⟨ly,hLY,hLYN⟩:=exact_factor_exists211 w (L y) 1 (by simpa using hY.1) hY.2
  obtain ⟨lz,hLZ,hLZN⟩:=exact_factor_exists211 w (L z) 1 (by simpa using hZ.1) hZ.2
  have hw : w≠0 := by dsimp [w];exact_mod_cast hr.ne_zero
  have hd : w^4*(j0^2*R0-(e0*lx*ly*lz)*c)=0 := by
    rw [hJ,he,hLX,hLY,hLZ] at hR
    linear_combination hR
  have hEq : j0^2*R0=(e0*lx*ly*lz)*c :=
    sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (pow_ne_zero _ hw))
  have zNonzero (n : ℤ) (hn : ¬(r:ℤ)∣n) : (n:ZMod r)≠0 :=
    fun H=>hn ((ZMod.intCast_zmod_eq_zero_iff_dvd n r).mp H)
  have noDiv (n : ℤ) (hn : (n:ZMod r)≠0) : ¬(r:ℤ)∣n :=
    fun H=>hn ((ZMod.intCast_zmod_eq_zero_iff_dvd n r).mpr H)
  have hJ2 : ¬(r:ℤ)∣j0^2 := by
    apply noDiv
    push_cast
    exact pow_ne_zero _ (zNonzero j0 hJN)
  have hL4 : ¬(r:ℤ)∣e0*lx*ly*lz := by
    apply noDiv
    push_cast
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zNonzero e0 heN) (zNonzero lx hLXN))
      (zNonzero ly hLYN)) (zNonzero lz hLZN)
  have hVal (k : ℕ) : w^k∣R0 ↔ w^k∣c := by
    change (r:ℤ)^k∣R0 ↔ (r:ℤ)^k∣c
    rw [←prime_power_cancel211 r hr (j0^2) R0 hJ2 k,hEq,
      prime_power_cancel211 r hr (e0*lx*ly*lz) c hL4 k]
  have hC3 : w^3∣c := ⟨2*b1*g2,by dsimp [c,b,g];ring⟩
  obtain ⟨R1,hR1⟩:=(hVal 3).mpr hC3
  refine ⟨hVal,⟨j0^2*R1,?_⟩,R1,hR1,?_⟩
  · rw [hJ,hR1];ring
  · intro l hl hD
    rw [hR1] at hD
    exact strip_base211 r hr l R1 hl 3 hD

/-- For every prefix and every place in an omitted triple, the
upper prime has the exact valuation certificate. Coefficients
are the original moments with the forced r and r² removed. -/
private def BaseRules211 (S : Finset ℕ) (r p q B : ℕ) : Prop :=
  ∀ (V : Finset ℕ) (x y z : ℕ), V⊆S → 3 ≤ x → x < y → y < z →
    S\V={x,y,z} →
    let A : ℤ := ((r-1)*(p*q)*pProd174 V : ℕ)
    let b1 : ℤ := ((p-1)*(q-1)*pMinus174 V : ℕ)
    let D : ℤ := ((r^2+r+1)*(p*q)^2*pProd174 V : ℕ)
    let g2 : ℤ := ((p^2+p+1)*(q^2+q+1)*pPlus174 V : ℕ)
    (∀ X∈({x,y,z}:Finset ℕ), BaseContent211 r A b1 D g2 B (sigmaCarrier154 r) X) ∧
    BaseResultant211 r A b1 D g2 B (sigmaCarrier154 r) x y z

private theorem upper_prime_avoids211 {u r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hrs : r≠s) (hR : 4096 ≤ r) (hab : u+6=r^2*s)
    (hPhi : (u+6).totient=u.totient+12) :
    ¬r∣u ∧ ¬r∣u.totient := by
  have hU : r∣u+6 := ⟨r*s,by rw [hab];ring⟩
  have hPhiE : u.totient+12=r*(r-1)*(s-1) := by
    rw [←hPhi,hab,Nat.totient_mul (((Nat.coprime_primes hr hs).mpr hrs).pow_left _),
      Nat.totient_prime_pow hr (by decide : 0 < 2),Nat.totient_prime hs,pow_one]
  have hP : r∣u.totient+12 := ⟨(r-1)*(s-1),by rw [hPhiE];ring⟩
  constructor
  · intro H
    have I : r∣6 := by simpa using Nat.dvd_sub hU H
    have J := Nat.le_of_dvd (by decide : 0 < 6) I
    omega
  · intro H
    have I : r∣12 := by simpa using Nat.dvd_sub hP H
    have J := Nat.le_of_dvd (by decide : 0 < 12) I
    omega

private theorem base_rules211 {u r s p q m B : ℕ}
    (hr:r.Prime)(hs:s.Prime)(hrs:r≠s)
    (hp:p.Prime)(hq:q.Prime)(hpq:p≠q)(hR:4096 ≤ r)
    (hm: m≠0)(he:∀ t∈m.primeFactors,m.factorization t=1)
    (hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m)
    (hab:u+6=r^2*s)(hPhi:(u+6).totient=u.totient+12)
    (hB:0 < B)(hBr:B < r) :
    BaseRules211 m.primeFactors r p q B := by
  letI : Fact r.Prime := ⟨hr⟩
  obtain ⟨hNotU,hNotPhi⟩:=upper_prime_avoids211 hr hs hrs hR hab hPhi
  have hPQ:Nat.Coprime (p^2) (q^2):=(((Nat.coprime_primes hp hq).mpr hpq).pow_left 2).pow_right 2
  have hCM:Nat.Coprime (p^2*q^2) m:=Nat.Coprime.mul_left (hcp.pow_left _) (hcq.pow_left _)
  have hPh:u.totient=(p*q)*((p-1)*(q-1)*m.totient):=by
    rw[hU,Nat.totient_mul hCM,Nat.totient_mul hPQ,
      Nat.totient_prime_pow hp (by decide:0 < 2),Nat.totient_prime_pow hq (by decide:0 < 2)]
    ring
  obtain ⟨hMP,hMS⟩:=squarefree_moments154 hm he
  have hProd:pProd174 m.primeFactors=m:=product156 hm he
  have hNotFull : ¬r∣(p-1)*(q-1)*m.totient := by
    intro H
    exact hNotPhi (by rw [hPh];exact dvd_mul_of_dvd_right H _)
  have hNotM : ¬r∣m := by
    intro H
    exact hNotU (by rw [hU];exact dvd_mul_of_dvd_right H _)
  have hNotPM : ¬r∣m.totient := by
    intro H
    exact hNotFull (dvd_mul_of_dvd_right H _)
  have hNotR2 : ¬r∣r^2+r+1 := by
    intro H
    have E := (ZMod.natCast_eq_zero_iff (r^2+r+1) r).mpr H
    push_cast at E
    simpa using E
  have hNotB : ¬r∣B := by
    intro H
    have J := Nat.le_of_dvd hB H
    omega
  have hNotC : ¬r∣sigmaCarrier154 r := by
    intro H
    have E := (ZMod.natCast_eq_zero_iff (sigmaCarrier154 r) r).mpr H
    dsimp [sigmaCarrier154] at E
    push_cast at E
    have E' : (6:ZMod r)=0 := by simpa using E
    have I := (ZMod.natCast_eq_zero_iff 6 r).mp (by simpa using E')
    have J:=Nat.le_of_dvd (by decide : 0 < 6) I
    omega
  intro V x y z hV hx hxy hyz hXYZ
  let A : ℤ := ((r-1)*(p*q)*pProd174 V : ℕ)
  let b1 : ℤ := ((p-1)*(q-1)*pMinus174 V : ℕ)
  let D : ℤ := ((r^2+r+1)*(p*q)^2*pProd174 V : ℕ)
  let g2 : ℤ := ((p^2+p+1)*(q^2+q+1)*pPlus174 V : ℕ)
  change (∀ X∈({x,y,z}:Finset ℕ), BaseContent211 r A b1 D g2 B (sigmaCarrier154 r) X) ∧
    BaseResultant211 r A b1 D g2 B (sigmaCarrier154 r) x y z
  have hEach : ∀ X∈({x,y,z}:Finset ℕ), BaseContent211 r A b1 D g2 B (sigmaCarrier154 r) X := by
    intro X hX
    have hXW : X ∈ m.primeFactors\V := by rwa [hXYZ]
    have hXS : X∈m.primeFactors := (Finset.mem_sdiff.mp hXW).1
    have hXp := Nat.prime_of_mem_primeFactors hXS
    have hMX : pMinus174 V∣m.totient := by
      rw [hMP]
      exact Finset.prod_dvd_prod_of_subset V m.primeFactors (fun t=>t-1) hV
    have hMV : pProd174 V∣m := by
      rw [←hProd]
      exact Finset.prod_dvd_prod_of_subset V m.primeFactors (fun t=>t) hV
    have hNotB1 : ¬r∣(p-1)*(q-1)*pMinus174 V := by
      intro H
      exact hNotFull (H.trans (mul_dvd_mul_left _ hMX))
    have hNotD : ¬r∣(r^2+r+1)*(p*q)^2*pProd174 V := by
      intro H
      have HE : (r^2+r+1)*(p*q)^2*pProd174 V=
          (r^2+r+1)*((p*q)^2*pProd174 V) := by ring
      rw [HE] at H
      rcases hr.dvd_mul.mp H with H|H
      · exact hNotR2 H
      · have hD : ((p*q)^2*pProd174 V)∣u := by
          rw [hU,show p^2*q^2=(p*q)^2 by ring]
          exact mul_dvd_mul_left _ hMV
        exact hNotU (H.trans hD)
    have hNotX : ¬r∣X := fun H=>hNotM (H.trans (Nat.dvd_of_mem_primeFactors hXS))
    have hNotXm : ¬r∣X-1 := by
      intro H
      exact hNotPM (H.trans (by rw [hMP];exact Finset.dvd_prod_of_mem (fun t=>t-1) hXS))
    apply base_content211 r _ _ _ _ _ _ _ hr (by omega)
    · dsimp [b1];exact_mod_cast hNotB1
    · dsimp [D];exact_mod_cast hNotD
    · exact_mod_cast hNotB
    · exact_mod_cast hNotC
    · exact_mod_cast hNotX
    · have hX1 := hXp.one_le
      have E : ((X-1:ℕ):ℤ)=(X:ℤ)-1 := by simpa using Int.natCast_sub hX1
      rw [←E]
      exact_mod_cast hNotXm
  exact ⟨hEach,base_resultant211 r hr A b1 D g2 B (sigmaCarrier154 r) x y z
    (hEach x (by simp)) (hEach y (by simp)) (hEach z (by simp))⟩

/-- The two original fixed carriers admit an integral Bezout
identity with constant 348, so any shared prime is at most 29. -/
theorem carrier_sigma_gcd213 (r : ℕ) (hr : 1 ≤ r) :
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
theorem cofactor_above213 {r p q m B : ℕ}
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


/-- For a distinguished or already chosen prime k, both direct
product coefficients are divisible by k. If the totient coefficient
and residual B are units, the complementary determinant and entire
resultant have exact prime-support tests. The nonzero-square test
also screens candidate determinant divisors without factoring R. -/
private def PrefixPrime213 (k : ℕ) (a b d g B C X : ℤ) : Prop :=
  let w : ℤ := k
  let e:=b*d+g*a-2*b*g
  let h:=b*d-g*a
  let c:=2*b*g
  let t:=g*B-b*C
  let v:=b*C+g*B-c
  let U:=e*t+c*h
  let Q:=c^2-e*v
  let J:ℤ:=Int.gcd U Q
  let R:=e*Q^2-h*Q*U+c*U^2
  let L:=e*X^2-h*X+c
  (w∣J ↔ w∣g) ∧ (w∣R ↔ w∣g ∨ w∣C) ∧
  (w∣L ↔ w∣g ∨ w∣X+1) ∧
  w∣R+4*c^3*b*g*B*C ∧ w∣L-c*(1-X^2) ∧
  (¬w∣g → ∃ K : ℤ, ¬w∣K ∧ w∣c*(c-L)-K^2) ∧
  (¬w∣g → ∀ R0 : ℤ, R=J^2*R0 → (w∣R0 ↔ w∣C)) ∧
  (¬w∣g → ∀ D l : ℤ, D=(Int.gcd L J : ℤ) → L=D*l →
    (w∣l ↔ w∣X+1)) ∧
  (w∣g → w∣C → w^2∣J ∧ w^5∣R)

private theorem prefix_prime213 (k : ℕ) (a b d g B C X : ℤ)
    (hk : k.Prime) (hk2 : 2 < k)
    (ha : (k:ℤ)∣a) (hd : (k:ℤ)∣d) (hb : ¬(k:ℤ)∣b)
    (hB : ¬(k:ℤ)∣B) (hX : ¬(k:ℤ)∣X) (hXm : ¬(k:ℤ)∣X-1) :
    PrefixPrime213 k a b d g B C X := by
  letI : Fact k.Prime := ⟨hk⟩
  let w:ℤ:=k
  let e:=b*d+g*a-2*b*g
  let h:=b*d-g*a
  let c:=2*b*g
  let t:=g*B-b*C
  let v:=b*C+g*B-c
  let U:=e*t+c*h
  let Q:=c^2-e*v
  let J:ℤ:=Int.gcd U Q
  let R:=e*Q^2-h*Q*U+c*U^2
  let L:=e*X^2-h*X+c
  change (w∣J ↔ w∣g) ∧ (w∣R ↔ w∣g ∨ w∣C) ∧
    (w∣L ↔ w∣g ∨ w∣X+1) ∧
    w∣R+4*c^3*b*g*B*C ∧ w∣L-c*(1-X^2) ∧
    (¬w∣g → ∃ K : ℤ, ¬w∣K ∧ w∣c*(c-L)-K^2) ∧
    (¬w∣g → ∀ R0 : ℤ,R=J^2*R0 → (w∣R0 ↔ w∣C)) ∧
    (¬w∣g → ∀ D l : ℤ,D=(Int.gcd L J : ℤ) → L=D*l → (w∣l ↔ w∣X+1)) ∧
    (w∣g → w∣C → w^2∣J ∧ w^5∣R)
  have zDvd (n : ℤ) : w∣n ↔ (n:ZMod k)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd n k).symm
  have za := (zDvd a).mp ha
  have zd := (zDvd d).mp hd
  have zb : (b:ZMod k)≠0 := fun H=>hb ((zDvd b).mpr H)
  have zB : (B:ZMod k)≠0 := fun H=>hB ((zDvd B).mpr H)
  have zX : (X:ZMod k)≠0 := fun H=>hX ((zDvd X).mpr H)
  have zXm : ((X:ZMod k)-1)≠0 := by
    intro H
    exact hXm ((zDvd (X-1)).mpr (by push_cast;exact H))
  have zTwo : (2:ZMod k)≠0 := by
    intro H
    have H' : k∣2 := (ZMod.natCast_eq_zero_iff 2 k).mp (by simpa using H)
    have J' := Nat.le_of_dvd (by decide : 0 < 2) H'
    omega
  have zFour : (4:ZMod k)≠0 := by
    have E : (4:ZMod k)=2*2 := by ring
    rw [E]
    exact mul_ne_zero zTwo zTwo
  have ze : (e:ZMod k)=-(c:ZMod k) := by dsimp [e,c];push_cast;rw [za,zd];ring
  have zh : (h:ZMod k)=0 := by simp [h,za,zd]
  have zc : (c:ZMod k)=2*(b:ZMod k)*(g:ZMod k) := by simp [c]
  have zU : (U:ZMod k)=(c:ZMod k)*((b:ZMod k)*(C:ZMod k)-(g:ZMod k)*(B:ZMod k)) := by
    dsimp only [U,t]
    push_cast
    rw [ze,zh]
    ring
  have zQ : (Q:ZMod k)=(c:ZMod k)*((b:ZMod k)*(C:ZMod k)+(g:ZMod k)*(B:ZMod k)) := by
    dsimp only [Q,v]
    push_cast
    rw [ze]
    ring
  have zR : (R:ZMod k)=-4*(c:ZMod k)^3*(b:ZMod k)*(g:ZMod k)*(B:ZMod k)*(C:ZMod k) := by
    dsimp only [R]
    push_cast
    rw [ze,zh,zU,zQ]
    ring
  have zL : (L:ZMod k)=-(c:ZMod k)*((X:ZMod k)-1)*((X:ZMod k)+1) := by
    dsimp only [L]
    push_cast
    rw [ze,zh]
    ring
  have zDiff : ((Q-U:ℤ):ZMod k)=2*(c:ZMod k)*(g:ZMod k)*(B:ZMod k) := by
    push_cast
    rw [zQ,zU]
    ring
  have hJ : w∣J ↔ w∣g := by
    constructor
    · intro H
      have hU := H.trans (Int.gcd_dvd_left U Q)
      have hQ := H.trans (Int.gcd_dvd_right U Q)
      have E := (zDvd (Q-U)).mp (dvd_sub hQ hU)
      rw [zDiff,zc] at E
      have Z : (g:ZMod k)=0 := by simpa [mul_eq_zero, zTwo, zb, zB] using E
      exact (zDvd g).mpr Z
    · intro H
      have zg := (zDvd g).mp H
      exact Int.dvd_coe_gcd ((zDvd U).mpr (by simp [zU,zc,zg]))
        ((zDvd Q).mpr (by simp [zQ,zc,zg]))
  have hR : w∣R ↔ w∣g ∨ w∣C := by
    rw [zDvd R,zDvd g,zDvd C,zR,zc]
    simp [mul_eq_zero,zTwo,zFour,zb,zB]
  have hL : w∣L ↔ w∣g ∨ w∣X+1 := by
    rw [zDvd L,zDvd g,zDvd (X+1),zL,zc]
    push_cast
    simp [mul_eq_zero,zTwo,zb,zXm]
  refine ⟨hJ,hR,hL,?_,?_,?_,?_,?_,?_⟩
  · apply (zDvd _).mpr
    push_cast
    rw [zR]
    ring
  · apply (zDvd _).mpr
    push_cast
    rw [zL]
    ring
  · intro hg
    have zg : (g:ZMod k)≠0 := fun H=>hg ((zDvd g).mpr H)
    refine ⟨c*X,?_,?_⟩
    · intro H
      have E := (zDvd _).mp H
      push_cast at E
      rw [zc] at E
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero zTwo zb) zg) zX) E
    · apply (zDvd _).mpr
      push_cast
      rw [zL]
      ring
  · intro hg R0 hR0
    have hJN : ¬w∣J := fun H=>hg (hJ.mp H)
    have hJ2 : ¬w∣J^2 := by
      intro H
      apply hJN
      apply (zDvd _).mpr
      have E := (zDvd _).mp H
      push_cast at E
      by_contra H
      exact (pow_ne_zero _ H) E
    have E := prime_power_cancel211 k hk (J^2) R0 hJ2 1
    simp only [pow_one] at E
    rw [←E,←hR0,hR]
    exact or_iff_right hg
  · intro hg D l hDE hLE
    have hJN : ¬w∣J := fun H=>hg (hJ.mp H)
    have hDN : ¬w∣D := by
      rw [hDE]
      exact fun H=>hJN (H.trans (Int.gcd_dvd_right L J))
    have E := prime_power_cancel211 k hk D l hDN 1
    simp only [pow_one] at E
    rw [←E,←hLE,hL]
    exact or_iff_right hg
  · intro hg hC
    have he : w∣e := by dsimp [e];exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right ha _)) (dvd_mul_of_dvd_right hg _)
    have hh : w∣h := by dsimp [h];exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right ha _)
    have hc : w∣c := by dsimp [c];exact dvd_mul_of_dvd_right hg _
    have ht : w∣t := by dsimp [t];exact dvd_sub (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_right hC _)
    have hv : w∣v := by dsimp [v];exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hC _) (dvd_mul_of_dvd_left hg _)) hc
    have mul2 (a b : ℤ) (ha : w∣a) (hb : w∣b) : w^2∣a*b := by simpa only [pow_two] using mul_dvd_mul ha hb
    have hU2 : w^2∣U := by dsimp [U];exact dvd_add (mul2 _ _ he ht) (mul2 _ _ hc hh)
    have hQ2 : w^2∣Q := by dsimp [Q];exact dvd_sub (by simpa only [pow_two] using mul2 _ _ hc hc) (mul2 _ _ he hv)
    have hJ2 : w^2∣J := Int.dvd_coe_gcd hU2 hQ2
    have mul5 (a b c : ℤ) (ha : w∣a) (hb : w^2∣b) (hc : w^2∣c) : w^5∣a*b*c := by
      have E : w*w^2*w^2=w^5 := by ring
      rw [←E]
      exact mul_dvd_mul (mul_dvd_mul ha hb) hc
    have hR5 : w^5∣R := by
      dsimp [R]
      exact dvd_add (dvd_sub (by simpa only [pow_two,mul_assoc] using mul5 e Q Q he hQ2 hQ2)
        (mul5 h Q U hh hQ2 hU2)) (by simpa only [pow_two,mul_assoc] using mul5 c U U hc hU2 hU2)
    exact ⟨hJ2,hR5⟩

/-- The moment equations give the exact successor criterion for any
prime of the selected prefix (the predecessor condition is forced). -/
private theorem prefix_moment213 (k : ℕ) (a b d g B C x y z : ℤ)
    (hk : k.Prime) (ha : (k:ℤ)∣a) (hd : (k:ℤ)∣d)
    (hB : ¬(k:ℤ)∣B)
    (hPhi : a*(x*y*z)=b*((x-1)*(y-1)*(z-1))+B)
    (hSig : g*((x+1)*(y+1)*(z+1))=d*(x*y*z)+C) :
    (¬(k:ℤ)∣b) ∧ (¬(k:ℤ)∣x-1) ∧ (¬(k:ℤ)∣y-1) ∧ (¬(k:ℤ)∣z-1) ∧
    ((k:ℤ)∣C ↔ (k:ℤ)∣g ∨ (k:ℤ)∣x+1 ∨ (k:ℤ)∣y+1 ∨ (k:ℤ)∣z+1) := by
  letI : Fact k.Prime := ⟨hk⟩
  let w:ℤ:=k
  have hP : ¬w∣b*((x-1)*(y-1)*(z-1)) := by
    intro H
    have J := dvd_sub (dvd_mul_of_dvd_left ha (x*y*z)) H
    have E : a*(x*y*z)-b*((x-1)*(y-1)*(z-1))=B := by linarith only [hPhi]
    rw [E] at J
    exact hB J
  refine ⟨fun H=>hP (dvd_mul_of_dvd_left H _),?_,?_,?_,?_⟩
  · intro H
    exact hP (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left H _) _) _)
  · intro H
    exact hP (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right H _) _) _)
  · intro H
    exact hP (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right H _) _)
  have zDvd (a : ℤ) : w∣a ↔ (a:ZMod k)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd a k).symm
  have zd := (zDvd d).mp hd
  have E := congrArg (fun a : ℤ => (a:ZMod k)) hSig
  push_cast at E
  rw [zd] at E
  simp only [zero_mul,zero_add] at E
  rw [zDvd C,←E,zDvd g,zDvd (x+1),zDvd (y+1),zDvd (z+1)]
  push_cast
  simp only [mul_eq_zero]
  tauto


/-- Every nonzero class different from ±1 has a unique positive
representative up to sign between 2 and (k−1)/2. -/
private theorem short_residue213 (k : ℕ) (hk : k.Prime) (hk2 : 2 < k)
    (X : ZMod k) (hX : X≠0) (hOne : X≠1) (hNeg : X≠-1) :
    ∃ n : ℕ, 2 ≤ n ∧ 2*n < k ∧ ((n:ZMod k)^2=X^2) := by
  letI : Fact k.Prime := ⟨hk⟩
  letI : NeZero X := ⟨hX⟩
  let i:=X.val
  let j:=(-X).val
  have hi : (i:ZMod k)=X := ZMod.natCast_zmod_val X
  have hj : (j:ZMod k)=-X := ZMod.natCast_zmod_val (-X)
  have hiLt : i < k := ZMod.val_lt X
  have hji : j=k-i := ZMod.val_neg_of_ne_zero X
  have hi2 : 2 ≤ i := by
    by_contra! H
    rcases (show i=0 ∨ i=1 by omega) with E|E
    · rw [E,Nat.cast_zero] at hi
      exact hX hi.symm
    · rw [E,Nat.cast_one] at hi
      exact hOne hi.symm
  have hj2 : 2 ≤ j := by
    by_contra! H
    rcases (show j=0 ∨ j=1 by omega) with E|E
    · rw [E,Nat.cast_zero] at hj
      exact hX (neg_eq_zero.mp hj.symm)
    · rw [E,Nat.cast_one] at hj
      exact hNeg (by linear_combination hj)
  obtain ⟨v,hv⟩ := hk.odd_of_ne_two (by omega)
  by_cases H : 2*i < k
  · exact ⟨i,hi2,H,by rw [hi]⟩
  · exact ⟨j,hj2,by omega,by rw [hj];ring⟩

/-- Precisely (k−3)/2 distinct residues survive the two-sided
nonzero square test. This is an exact count, not a heuristic
probability of an integer divisor surviving. -/
theorem prefix_residue_card213 (k : ℕ) (hk : k.Prime) (hk2 : 2 < k)
    (c : ZMod k) (hc : c≠0) :
    ((Finset.Icc 2 ((k-1)/2)).image (fun n : ℕ=>c*(1-(n:ZMod k)^2))).card=(k-3)/2 := by
  letI : Fact k.Prime := ⟨hk⟩
  have hInj : Set.InjOn (fun n : ℕ=>c*(1-(n:ZMod k)^2)) (↑(Finset.Icc 2 ((k-1)/2)):Set ℕ) := by
    intro i hi j hj hEq
    have hi' := Finset.mem_Icc.mp (show i∈Finset.Icc 2 ((k-1)/2) from hi)
    have hj' := Finset.mem_Icc.mp (show j∈Finset.Icc 2 ((k-1)/2) from hj)
    have hE := mul_left_cancel₀ hc hEq
    have E : ((i:ZMod k)-(j:ZMod k))*((i:ZMod k)+(j:ZMod k))=0 := by
      linear_combination -hE
    rcases mul_eq_zero.mp E with E|E
    · have hEq' := sub_eq_zero.mp E
      have H := (ZMod.natCast_eq_natCast_iff' i j k).mp hEq'
      rwa [Nat.mod_eq_of_lt (by omega : i < k),Nat.mod_eq_of_lt (by omega : j < k)] at H
    · have H : ((i+j:ℕ):ZMod k)=0 := by push_cast;exact E
      have I := (ZMod.natCast_eq_zero_iff (i+j) k).mp H
      have L := Nat.le_of_dvd (by omega : 0 < i+j) I
      omega
  rw [Finset.card_image_of_injOn hInj,Nat.card_Icc]
  omega


/-- If a selected prime also divides g, all first-level determinants
contain it. At the second level the normalized quadratic reduces
to a single affine congruence, because X−1 is already a unit. -/
private def PrefixLift213 (k : ℕ) (a0 b d0 g0 X : ℤ) : Prop :=
  let w : ℤ := k
  let a:=w*a0
  let d:=w*d0
  let g:=w*g0
  let e:=b*d+g*a-2*b*g
  let h:=b*d-g*a
  let c:=2*b*g
  let L:=e*X^2-h*X+c
  (w∣L) ∧ (w^2∣L ↔ w∣(d0-2*g0)*X-2*g0)

private theorem prefix_lift213 (k : ℕ) (a0 b d0 g0 X : ℤ)
    (hk : k.Prime) (hb : ¬(k:ℤ)∣b) (hXm : ¬(k:ℤ)∣X-1) :
    PrefixLift213 k a0 b d0 g0 X := by
  letI : Fact k.Prime := ⟨hk⟩
  let w:ℤ:=k
  let a:=w*a0
  let d:=w*d0
  let g:=w*g0
  let e:=b*d+g*a-2*b*g
  let h:=b*d-g*a
  let c:=2*b*g
  let L:=e*X^2-h*X+c
  change w∣L ∧ (w^2∣L ↔ w∣(d0-2*g0)*X-2*g0)
  let L0:=b*(X-1)*((d0-2*g0)*X-2*g0)+w*g0*a0*(X^2+X)
  have hL : L=w*L0 := by dsimp [L,L0,e,h,c,a,d,g];ring
  have hw : w≠0 := by dsimp [w];exact_mod_cast hk.ne_zero
  have hDiv : w^2∣L ↔ w∣L0 := by
    constructor
    · rintro ⟨j,hj⟩
      have E : w*(L0-w*j)=0 := by linear_combination hj-hL
      exact ⟨j,sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left hw)⟩
    · rintro ⟨j,hj⟩
      exact ⟨j,by rw [hL,hj];ring⟩
  have zDvd (n : ℤ) : w∣n ↔ (n:ZMod k)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd n k).symm
  have zB : (b:ZMod k)≠0 := fun H=>hb ((zDvd b).mpr H)
  have zXm : ((X:ZMod k)-1)≠0 := fun H=>hXm ((zDvd (X-1)).mpr (by push_cast;exact H))
  refine ⟨⟨L0,hL⟩,?_⟩
  rw [hDiv,zDvd L0,zDvd ((d0-2*g0)*X-2*g0)]
  have E : (L0:ZMod k)=(b:ZMod k)*((X:ZMod k)-1)*
      (((d0:ZMod k)-2*(g0:ZMod k))*(X:ZMod k)-2*(g0:ZMod k)) := by
    simp [L0,w]
  rw [E]
  push_cast
  simp [mul_eq_zero,zB,zXm]

/-- With d/k a unit, the exceptional second-level determinant
residue is unique if it exists. In particular a prime with k²|g
never occurs to second order in a determinant of an omitted prime. -/
private theorem prefix_lift_unique213 (k : ℕ) (d0 g0 X Y : ℤ)
    (hk : k.Prime) (hk2 : 2 < k) (hd : ¬(k:ℤ)∣d0)
    (hX : (k:ℤ)∣(d0-2*g0)*X-2*g0) (hY : (k:ℤ)∣(d0-2*g0)*Y-2*g0) :
    (k:ℤ)∣X-Y := by
  letI : Fact k.Prime := ⟨hk⟩
  have zDvd (n : ℤ) : (k:ℤ)∣n ↔ (n:ZMod k)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd n k).symm
  have zTwo : (2:ZMod k)≠0 := by
    intro H
    have H' := (ZMod.natCast_eq_zero_iff 2 k).mp (by simpa using H)
    have J := Nat.le_of_dvd (by decide : 0 < 2) H'
    omega
  have E := (zDvd _).mp hX
  have F := (zDvd _).mp hY
  push_cast at E F
  have hSlope : (d0:ZMod k)-2*(g0:ZMod k)≠0 := by
    intro H
    rw [H,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at E
    have hg := E.resolve_left zTwo
    rw [hg,mul_zero,sub_zero] at H
    exact hd ((zDvd _).mpr H)
  have hDiff : ((d0:ZMod k)-2*(g0:ZMod k))*((X:ZMod k)-(Y:ZMod k))=0 := by
    linear_combination E-F
  apply (zDvd _).mpr
  push_cast
  exact (mul_eq_zero.mp hDiff).resolve_left hSlope

private theorem prefix_lift_no_extra213 (k : ℕ) (d0 g0 X : ℤ)
    (hk : k.Prime) (hd : ¬(k:ℤ)∣d0) (hg : (k:ℤ)∣g0) (hX : ¬(k:ℤ)∣X) :
    ¬(k:ℤ)∣(d0-2*g0)*X-2*g0 := by
  letI : Fact k.Prime := ⟨hk⟩
  have zDvd (n : ℤ) : (k:ℤ)∣n ↔ (n:ZMod k)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd n k).symm
  intro H
  have E := (zDvd _).mp H
  have zg := (zDvd _).mp hg
  push_cast at E
  simp only [zg,mul_zero,sub_zero] at E
  rcases mul_eq_zero.mp E with E|E
  · exact hd ((zDvd _).mpr E)
  · exact hX ((zDvd _).mpr E)


/-- For a selected cofactor prime k dividing the sigma carrier,
the direct d coefficient has at most one k factor, because the
cofactor is squarefree and the fixed sigma coefficient is a unit. -/
private theorem prefix_d_exact213 {r p q m k : ℕ} (V : Finset ℕ)
    (hR : 4096 ≤ r) (hp : p.Prime) (hq : q.Prime)
    (hcp : p.Coprime m) (hcq : q.Coprime m)
    (hm : m≠0) (he : ∀ t∈m.primeFactors,m.factorization t=1)
    (hk : k.Prime) (hkr : r < k) (hks : k∈m.primeFactors)
    (hV : V⊆m.primeFactors) (hC : k∣sigmaCarrier154 r) :
    ¬(k:ℤ)^2∣((r^2+r+1)*(p*q)^2*pProd174 V:ℕ) := by
  let A:=(r^2+r+1)*(p*q)^2
  have hCoeff : ¬k∣r^2+r+1 := by
    intro H
    have E : (r^3+2*r+4)*(r^2+r+1)=r*sigmaCarrier154 r+4 := by
      dsimp [sigmaCarrier154];ring
    have J := Nat.dvd_sub (dvd_mul_of_dvd_right H (r^3+2*r+4)) (dvd_mul_of_dvd_right hC r)
    rw [E,Nat.add_sub_cancel_left] at J
    have I := Nat.le_of_dvd (by decide : 0 < 4) J
    omega
  have hkpq : ¬k∣p*q := by
    intro H
    rcases hk.dvd_mul.mp H with H|H
    · rcases (Nat.dvd_prime hp).mp H with H|H
      · have := hk.two_le;omega
      · exact (hp.coprime_iff_not_dvd.mp hcp) (H ▸ Nat.dvd_of_mem_primeFactors hks)
    · rcases (Nat.dvd_prime hq).mp H with H|H
      · have := hk.two_le;omega
      · exact (hq.coprime_iff_not_dvd.mp hcq) (H ▸ Nat.dvd_of_mem_primeFactors hks)
  have hNA : ¬(k:ℤ)∣(A:ℤ) := by
    intro H
    have H' : k∣A := by exact_mod_cast H
    dsimp [A] at H'
    rcases hk.dvd_mul.mp H' with H'|H'
    · exact hCoeff H'
    · exact hkpq (hk.dvd_of_dvd_pow H')
  have hVProd : pProd174 V∣m := by
    rw [←product156 hm he]
    exact Finset.prod_dvd_prod_of_subset V m.primeFactors (fun t=>t) hV
  intro H
  have H' : (k:ℤ)^2 ∣ (A:ℤ)*(pProd174 V:ℤ) := by exact_mod_cast H
  have J := (prime_power_cancel211 k hk A (pProd174 V) hNA 2).mp H'
  have J' : k^2∣pProd174 V := by exact_mod_cast J
  have K := (hk.pow_dvd_iff_le_factorization hm).mp (J'.trans hVProd)
  rw [he k hks] at K
  omega


/-- Exact selected-prime content when the sigma-prefix coefficient has at least two factors of the selected prime, and the direct and sigma carrier coefficients have exactly one. -/
private def HeavyContent213 (r : ℕ) (a0 b1 d0 g2 B C0 X : ℤ) : Prop :=
  let w:ℤ:=r
  let a:=w*a0
  let b:=b1
  let d:=w*d0
  let g:=w^2*g2
  let C:=w*C0
  let e:=b*d+g*a-2*b*g
  let h:=b*d-g*a
  let c:=2*b*g
  let t:=g*B-b*C
  let v:=b*C+g*B-c
  let U:=e*t+c*h
  let Q:=c^2-e*v
  let J:ℤ:=Int.gcd U Q
  let L:=e*X^2-h*X+c
  let D:ℤ:=Int.gcd L J
  (w∣e ∧ ¬w^2∣e) ∧ (w∣h ∧ ¬w^2∣h) ∧
  (w^2∣U ∧ ¬w^3∣U) ∧ (w^2∣Q ∧ ¬w^3∣Q) ∧
  (w^2∣J ∧ ¬w^3∣J) ∧ (w∣L ∧ ¬w^2∣L) ∧
  (w∣D ∧ ¬w^2∣D) ∧
  (∀ l : ℤ, L=D*l → ¬w∣l) ∧
  (∃ K : ℤ, Q-U=w*g*K ∧ ¬w∣K)

private theorem heavy_content213 (r : ℕ) (a0 b1 d0 g2 B C0 X : ℤ)
    (hr : r.Prime) (hr3 : 3 < r)
    (hb1 : ¬(r:ℤ)∣b1) (hd : ¬(r:ℤ)∣d0)
    (hB : ¬(r:ℤ)∣B) (hC : ¬(r:ℤ)∣C0)
    (hX : ¬(r:ℤ)∣X) (hXm : ¬(r:ℤ)∣X-1) :
    HeavyContent213 r a0 b1 d0 g2 B C0 X := by
  letI : Fact r.Prime := ⟨hr⟩
  let w:ℤ:=r
  let a:=w*a0
  let b:=b1
  let d:=w*d0
  let g:=w^2*g2
  let C:=w*C0
  let e:=b*d+g*a-2*b*g
  let h:=b*d-g*a
  let c:=2*b*g
  let t:=g*B-b*C
  let v:=b*C+g*B-c
  let U:=e*t+c*h
  let Q:=c^2-e*v
  let J:ℤ:=Int.gcd U Q
  let L:=e*X^2-h*X+c
  let D:ℤ:=Int.gcd L J
  change (w∣e ∧ ¬w^2∣e) ∧ (w∣h ∧ ¬w^2∣h) ∧
    (w^2∣U ∧ ¬w^3∣U) ∧ (w^2∣Q ∧ ¬w^3∣Q) ∧
    (w^2∣J ∧ ¬w^3∣J) ∧ (w∣L ∧ ¬w^2∣L) ∧
    (w∣D ∧ ¬w^2∣D) ∧
    (∀ l : ℤ,L=D*l → ¬w∣l) ∧
    (∃ K : ℤ,Q-U=w*g*K ∧ ¬w∣K)
  let e0:=b1*d0+w^2*g2*a0-2*w*b1*g2
  let h0:=b1*d0-w^2*g2*a0
  let c0:=2*w*b1*g2
  let t0:=w*g2*B-b1*C0
  let v0:=b1*C0+w*g2*B-c0
  let U0:=e0*t0+c0*h0
  let Q0:=c0^2-e0*v0
  let L0:=e0*X^2-h0*X+c0
  let K0:=4*b1*g*a0-2*e0*B
  have hw : w≠0 := by dsimp [w];exact_mod_cast hr.ne_zero
  have he : e=w*e0 := by dsimp [e,e0,a,b,d,g];ring
  have hh : h=w*h0 := by dsimp [h,h0,a,b,d,g];ring
  have hc : c=w*c0 := by dsimp [c,c0,b,g];ring
  have ht : t=w*t0 := by dsimp [t,t0,b,g,C];ring
  have hv : v=w*v0 := by dsimp [v,v0,b,g,C,c,c0];ring
  have hUE : U=w^2*U0 := by dsimp only [U,U0];rw [he,ht,hc,hh];ring
  have hQE : Q=w^2*Q0 := by dsimp only [Q,Q0];rw [hc,he,hv];ring
  have hLE : L=w*L0 := by dsimp only [L,L0];rw [he,hh,hc];ring
  have hK : Q-U=w*g*K0 := by dsimp [Q,U,c,h,e,t,v,K0,a,b,d,g,C,e0];ring
  have zNonzero (n : ℤ) (hn : ¬(r:ℤ)∣n) : (n:ZMod r)≠0 :=
    fun H=>hn ((ZMod.intCast_zmod_eq_zero_iff_dvd n r).mp H)
  have noDiv (n : ℤ) (hn : (n:ZMod r)≠0) : ¬w∣n :=
    fun H=>hn ((ZMod.intCast_zmod_eq_zero_iff_dvd n r).mpr H)
  have zb:=zNonzero b1 hb1
  have zd:=zNonzero d0 hd
  have zB:=zNonzero B hB
  have zC:=zNonzero C0 hC
  have zX:=zNonzero X hX
  have zXm:=zNonzero (X-1) hXm
  push_cast at zXm
  have ze : (e0:ZMod r)=(b1:ZMod r)*(d0:ZMod r) := by simp [e0,w]
  have zh : (h0:ZMod r)=(b1:ZMod r)*(d0:ZMod r) := by simp [h0,w]
  have zc : (c0:ZMod r)=0 := by simp [c0,w]
  have zt : (t0:ZMod r)=-(b1:ZMod r)*(C0:ZMod r) := by simp [t0,w]
  have zv : (v0:ZMod r)=(b1:ZMod r)*(C0:ZMod r) := by simp [v0,w,c0]
  have zU : (U0:ZMod r)= -((b1:ZMod r)^2*(d0:ZMod r)*(C0:ZMod r)) := by
    dsimp only [U0]
    push_cast
    rw [ze,zt,zc,zh]
    ring
  have zQ : (Q0:ZMod r)= -((b1:ZMod r)^2*(d0:ZMod r)*(C0:ZMod r)) := by
    dsimp only [Q0]
    push_cast
    rw [zc,ze,zv]
    ring
  have zL : (L0:ZMod r)=(b1:ZMod r)*(d0:ZMod r)*(X:ZMod r)*((X:ZMod r)-1) := by
    dsimp only [L0]
    push_cast
    rw [ze,zh,zc]
    ring
  have zK : (K0:ZMod r)= -2*(b1:ZMod r)*(d0:ZMod r)*(B:ZMod r) := by
    have zg : (g:ZMod r)=0 := by simp [g,w]
    dsimp only [K0]
    push_cast
    rw [ze,zg]
    ring
  have zr2 : (2:ZMod r)≠0 := by
    intro H
    have H' : r∣2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using H)
    have J' := Nat.le_of_dvd (by decide : 0 < 2) H'
    omega
  have hEN := noDiv e0 (by rw [ze];exact mul_ne_zero zb zd)
  have hHN := noDiv h0 (by rw [zh];exact mul_ne_zero zb zd)
  have hUN := noDiv U0 (by rw [zU];exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ zb) zd) zC))
  have hQN := noDiv Q0 (by rw [zQ];exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ zb) zd) zC))
  have hLN := noDiv L0 (by rw [zL];exact mul_ne_zero (mul_ne_zero (mul_ne_zero zb zd) zX) zXm)
  have hKN := noDiv K0 (by rw [zK];exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr zr2) zb) zd) zB)
  have hDVe : w∣e := ⟨e0,he⟩
  have hDVh : w∣h := ⟨h0,hh⟩
  have hDVU : w^2∣U := ⟨U0,hUE⟩
  have hDVQ : w^2∣Q := ⟨Q0,hQE⟩
  have hDVL : w∣L := ⟨L0,hLE⟩
  have hNoE : ¬w^2∣e := by simpa using exact_power211 w e e0 1 hw (by simpa using he) hEN
  have hNoH : ¬w^2∣h := by simpa using exact_power211 w h h0 1 hw (by simpa using hh) hHN
  have hNoU : ¬w^3∣U := exact_power211 w U U0 2 hw hUE hUN
  have hNoQ : ¬w^3∣Q := exact_power211 w Q Q0 2 hw hQE hQN
  have hNoL : ¬w^2∣L := by simpa using exact_power211 w L L0 1 hw (by simpa using hLE) hLN
  have hDVJ : w^2∣J := Int.dvd_coe_gcd hDVU hDVQ
  have hNoJ : ¬w^3∣J := fun H=>hNoU (H.trans (Int.gcd_dvd_left U Q))
  have hwJ : w∣J := (show w∣w^2 by exact ⟨w,by ring⟩).trans hDVJ
  have hDVD : w∣D := Int.dvd_coe_gcd hDVL hwJ
  have hNoD : ¬w^2∣D := fun H=>hNoL (H.trans (Int.gcd_dvd_left L J))
  have hNoQuot (l : ℤ) (hl : L=D*l) : ¬w∣l := by
    intro H
    have h := mul_dvd_mul hDVD H
    rw [←pow_two,←hl] at h
    exact hNoL h
  exact ⟨⟨hDVe,hNoE⟩,⟨hDVh,hNoH⟩,⟨hDVU,hNoU⟩,⟨hDVQ,hNoQ⟩,
    ⟨hDVJ,hNoJ⟩,⟨hDVL,hNoL⟩,⟨hDVD,hNoD⟩,hNoQuot,⟨K0,hK,hKN⟩⟩


private def HeavyResultant213 (r : ℕ) (a0 b1 d0 g2 B C0 x y z : ℤ) : Prop :=
  let w:ℤ:=r
  let a:=w*a0
  let b:=b1
  let d:=w*d0
  let g:=w^2*g2
  let C:=w*C0
  let e:=b*d+g*a-2*b*g
  let h:=b*d-g*a
  let c:=2*b*g
  let t:=g*B-b*C
  let v:=b*C+g*B-c
  let U:=e*t+c*h
  let Q:=c^2-e*v
  let J:ℤ:=Int.gcd U Q
  ∀ R0 : ℤ, J^2*R0=e*c*(e*x^2-h*x+c)*(e*y^2-h*y+c)*(e*z^2-h*z+c) →
    (∀ k : ℕ, w^k∣R0 ↔ w^k∣c) ∧ w^6∣J^2*R0 ∧
    ∃ R1 : ℤ,R0=w^2*R1 ∧ ∀ l : ℤ, ¬w∣l → l∣R0 → l∣R1

private theorem heavy_resultant213 (r : ℕ) (hr : r.Prime) (a0 b1 d0 g2 B C0 x y z : ℤ)
    (hx : HeavyContent213 r a0 b1 d0 g2 B C0 x)
    (hy : HeavyContent213 r a0 b1 d0 g2 B C0 y)
    (hz : HeavyContent213 r a0 b1 d0 g2 B C0 z) :
    HeavyResultant213 r a0 b1 d0 g2 B C0 x y z := by
  letI : Fact r.Prime := ⟨hr⟩
  let w:ℤ:=r
  let a:=w*a0
  let b:=b1
  let d:=w*d0
  let g:=w^2*g2
  let C:=w*C0
  let e:=b*d+g*a-2*b*g
  let h:=b*d-g*a
  let c:=2*b*g
  let t:=g*B-b*C
  let v:=b*C+g*B-c
  let U:=e*t+c*h
  let Q:=c^2-e*v
  let J:ℤ:=Int.gcd U Q
  let L (X : ℤ):=e*X^2-h*X+c
  change ∀ R0 : ℤ,J^2*R0=e*c*L x*L y*L z →
    (∀ k:ℕ,w^k∣R0 ↔ w^k∣c) ∧ w^6∣J^2*R0 ∧
      ∃ R1 : ℤ,R0=w^2*R1 ∧ ∀ l : ℤ, ¬w∣l → l∣R0 → l∣R1
  intro R0 hR
  change (w∣e ∧ ¬w^2∣e) ∧ (w∣h ∧ ¬w^2∣h) ∧
    (w^2∣U ∧ ¬w^3∣U) ∧ (w^2∣Q ∧ ¬w^3∣Q) ∧
    (w^2∣J ∧ ¬w^3∣J) ∧ (w∣L x ∧ ¬w^2∣L x) ∧ _ at hx
  have hY : w∣L y ∧ ¬w^2∣L y := hy.2.2.2.2.2.1
  have hZ : w∣L z ∧ ¬w^2∣L z := hz.2.2.2.2.2.1
  obtain ⟨e0,he,heN⟩:=exact_factor_exists211 w e 1 (by simpa using hx.1.1) hx.1.2
  obtain ⟨j0,hJ,hJN⟩:=exact_factor_exists211 w J 2 hx.2.2.2.2.1.1 hx.2.2.2.2.1.2
  obtain ⟨lx,hLX,hLXN⟩:=exact_factor_exists211 w (L x) 1 (by simpa using hx.2.2.2.2.2.1.1) hx.2.2.2.2.2.1.2
  obtain ⟨ly,hLY,hLYN⟩:=exact_factor_exists211 w (L y) 1 (by simpa using hY.1) hY.2
  obtain ⟨lz,hLZ,hLZN⟩:=exact_factor_exists211 w (L z) 1 (by simpa using hZ.1) hZ.2
  have hw : w≠0 := by dsimp [w];exact_mod_cast hr.ne_zero
  have hd : w^4*(j0^2*R0-(e0*lx*ly*lz)*c)=0 := by
    rw [hJ,he,hLX,hLY,hLZ] at hR
    linear_combination hR
  have hEq : j0^2*R0=(e0*lx*ly*lz)*c :=
    sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (pow_ne_zero _ hw))
  have zNonzero (n : ℤ) (hn : ¬(r:ℤ)∣n) : (n:ZMod r)≠0 :=
    fun H=>hn ((ZMod.intCast_zmod_eq_zero_iff_dvd n r).mp H)
  have noDiv (n : ℤ) (hn : (n:ZMod r)≠0) : ¬(r:ℤ)∣n :=
    fun H=>hn ((ZMod.intCast_zmod_eq_zero_iff_dvd n r).mpr H)
  have hJ2 : ¬(r:ℤ)∣j0^2 := by
    apply noDiv
    push_cast
    exact pow_ne_zero _ (zNonzero j0 hJN)
  have hL4 : ¬(r:ℤ)∣e0*lx*ly*lz := by
    apply noDiv
    push_cast
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zNonzero e0 heN) (zNonzero lx hLXN))
      (zNonzero ly hLYN)) (zNonzero lz hLZN)
  have hVal (k : ℕ) : w^k∣R0 ↔ w^k∣c := by
    change (r:ℤ)^k∣R0 ↔ (r:ℤ)^k∣c
    rw [←prime_power_cancel211 r hr (j0^2) R0 hJ2 k,hEq,
      prime_power_cancel211 r hr (e0*lx*ly*lz) c hL4 k]
  have hC3 : w^2∣c := ⟨2*b1*g2,by dsimp [c,b,g];ring⟩
  obtain ⟨R1,hR1⟩:=(hVal 2).mpr hC3
  refine ⟨hVal,⟨j0^2*R1,?_⟩,R1,hR1,?_⟩
  · rw [hJ,hR1];ring
  · intro l hl hD
    rw [hR1] at hD
    exact strip_base211 r hr l R1 hl 2 hD


/-- The two distinguished prime sieves combine without overlap or
loss in their independent residues, by the Chinese remainder
equivalence. The exact allowed class count modulo pq is the product
of their two folded-residue counts. -/
theorem prefix_residue_product213 (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) (hpq : p≠q)
    (cP : ZMod p) (cQ : ZMod q) (hP : cP≠0) (hQ : cQ≠0) :
    let SP := (Finset.Icc 2 ((p-1)/2)).image (fun n : ℕ=>cP*(1-(n:ZMod p)^2))
    let SQ := (Finset.Icc 2 ((q-1)/2)).image (fun n : ℕ=>cQ*(1-(n:ZMod q)^2))
    let E := ZMod.chineseRemainder ((Nat.coprime_primes hp hq).mpr hpq)
    ((SP.product SQ).map E.symm.toEquiv.toEmbedding).card =
      ((p-3)/2)*((q-3)/2) := by
  dsimp only
  rw [Finset.card_map,Finset.product_eq_sprod,Finset.card_product,prefix_residue_card213 p hp hp2 cP hP,
    prefix_residue_card213 q hq hq2 cQ hQ]

/-- At a selected prime with exact first-order direct content,
a second power in the sigma-prefix coefficient forces the fixed
sigma carrier to have exactly one factor of the prime. -/
private theorem heavy_carrier213 (k : ℕ) (d g C x y z : ℤ)
    (hk : k.Prime) (hd : ¬(k:ℤ)^2∣d) (hg : (k:ℤ)^2∣g)
    (hx : ¬(k:ℤ)∣x) (hy : ¬(k:ℤ)∣y) (hz : ¬(k:ℤ)∣z)
    (hSig : g*((x+1)*(y+1)*(z+1))=d*(x*y*z)+C) :
    ¬(k:ℤ)^2∣C := by
  letI : Fact k.Prime := ⟨hk⟩
  have zDvd (a : ℤ) : (k:ℤ)∣a ↔ (a:ZMod k)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd a k).symm
  have hP : ¬(k:ℤ)∣x*y*z := by
    intro H
    have E := (zDvd _).mp H
    push_cast at E
    rcases mul_eq_zero.mp E with E|E
    · rcases mul_eq_zero.mp E with E|E
      · exact hx ((zDvd _).mpr E)
      · exact hy ((zDvd _).mpr E)
    · exact hz ((zDvd _).mpr E)
  intro H
  have J := dvd_sub (dvd_mul_of_dvd_left hg ((x+1)*(y+1)*(z+1))) H
  rw [hSig,add_sub_cancel_right] at J
  exact hd ((prime_power_cancel211 k hk (x*y*z) d hP 2).mp (by rwa [mul_comm] at J))


/-- For a selected prime dividing the sigma prefix, the common
linear content has exact valuation two even when the sigma prefix
has only one factor of the prime. The second carrier and the
normalized sigma prefix cannot both vanish modulo the prime. -/
private theorem selected_gcd_exact215 (k : ℕ) (a0 b d0 g0 B C0 : ℤ)
    (hk : k.Prime) (hk2 : 2 < k)
    (hb : ¬(k:ℤ)∣b) (hd : ¬(k:ℤ)∣d0) (hB : ¬(k:ℤ)∣B)
    (hNon : ¬(k:ℤ)∣g0 ∨ ¬(k:ℤ)∣C0) :
    let w:ℤ:=k
    let a:=w*a0
    let d:=w*d0
    let g:=w*g0
    let C:=w*C0
    let e:=b*d+g*a-2*b*g
    let h:=b*d-g*a
    let c:=2*b*g
    let t:=g*B-b*C
    let v:=b*C+g*B-c
    let U:=e*t+c*h
    let Q:=c^2-e*v
    let J:ℤ:=Int.gcd U Q
    w^2∣J ∧ ¬w^3∣J := by
  letI : Fact k.Prime := ⟨hk⟩
  let w:ℤ:=k
  let a:=w*a0
  let d:=w*d0
  let g:=w*g0
  let C:=w*C0
  let e:=b*d+g*a-2*b*g
  let h:=b*d-g*a
  let c:=2*b*g
  let t:=g*B-b*C
  let v:=b*C+g*B-c
  let U:=e*t+c*h
  let Q:=c^2-e*v
  let J:ℤ:=Int.gcd U Q
  change w^2∣J ∧ ¬w^3∣J
  let e0:=b*d0+w*g0*a0-2*b*g0
  let h0:=b*d0-w*g0*a0
  let c0:=2*b*g0
  let t0:=g0*B-b*C0
  let v0:=b*C0+g0*B-c0
  let U0:=e0*t0+c0*h0
  let Q0:=c0^2-e0*v0
  have hw : w≠0 := by dsimp [w];exact_mod_cast hk.ne_zero
  have hE : e=w*e0 := by dsimp [e,e0,a,d,g];ring
  have hH : h=w*h0 := by dsimp [h,h0,a,d,g];ring
  have hC : c=w*c0 := by dsimp [c,c0,g];ring
  have hT : t=w*t0 := by dsimp [t,t0,g,C];ring
  have hV : v=w*v0 := by dsimp [v,v0,g,C,c,c0];ring
  have hUE : U=w^2*U0 := by dsimp only [U,U0];rw [hE,hH,hC,hT];ring
  have hQE : Q=w^2*Q0 := by dsimp only [Q,Q0];rw [hE,hC,hV];ring
  have hU2 : w^2∣U := ⟨U0,hUE⟩
  have hQ2 : w^2∣Q := ⟨Q0,hQE⟩
  have zDvd (n : ℤ) : w∣n ↔ (n:ZMod k)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd n k).symm
  have zb : (b:ZMod k)≠0 := fun H=>hb ((zDvd b).mpr H)
  have zd : (d0:ZMod k)≠0 := fun H=>hd ((zDvd d0).mpr H)
  have zB : (B:ZMod k)≠0 := fun H=>hB ((zDvd B).mpr H)
  have zTwo : (2:ZMod k)≠0 := by
    intro H
    have H' := (ZMod.natCast_eq_zero_iff 2 k).mp (by simpa using H)
    have J' := Nat.le_of_dvd (by decide : 0 < 2) H'
    omega
  have ze : (e0:ZMod k)=(b:ZMod k)*((d0:ZMod k)-2*(g0:ZMod k)) := by
    simp [e0,w]
    ring
  have zh : (h0:ZMod k)=(b:ZMod k)*(d0:ZMod k) := by simp [h0,w]
  have zc : (c0:ZMod k)=2*(b:ZMod k)*(g0:ZMod k) := by simp [c0]
  have zt : (t0:ZMod k)=(g0:ZMod k)*(B:ZMod k)-(b:ZMod k)*(C0:ZMod k) := by simp [t0]
  have zv : (v0:ZMod k)=(b:ZMod k)*(C0:ZMod k)+(g0:ZMod k)*(B:ZMod k)-(c0:ZMod k) := by simp [v0]
  have zDiff : (Q0:ZMod k)-(U0:ZMod k) = -2*(g0:ZMod k)*(e0:ZMod k)*(B:ZMod k) := by
    dsimp only [Q0,U0]
    push_cast
    rw [ze,zh,zt,zv,zc]
    ring
  have hNotPair : ¬(w∣U0 ∧ w∣Q0) := by
    rintro ⟨hU,hQ⟩
    have zU := (zDvd _).mp hU
    have zQ := (zDvd _).mp hQ
    by_cases zg0 : (g0:ZMod k)=0
    · have hNg : w∣g0 := (zDvd _).mpr zg0
      have hNC := hNon.resolve_left (by simpa using hNg)
      have zC0 : (C0:ZMod k)≠0 := fun H=>hNC ((zDvd C0).mpr H)
      have E : (U0:ZMod k) = -((b:ZMod k)^2*(d0:ZMod k)*(C0:ZMod k)) := by
        dsimp only [U0]
        push_cast
        rw [ze,zh,zc,zt,zg0]
        ring
      rw [E] at zU
      exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ zb) zd) zC0)) zU
    · by_cases zE : (e0:ZMod k)=0
      · have E : (Q0:ZMod k)=(c0:ZMod k)^2 := by dsimp only [Q0];push_cast;rw [zE];ring
        rw [E,zc] at zQ
        exact (pow_ne_zero _ (mul_ne_zero (mul_ne_zero zTwo zb) zg0)) zQ
      · rw [zU,zQ,sub_self] at zDiff
        exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr zTwo) zg0) zE) zB) zDiff.symm
  refine ⟨Int.dvd_coe_gcd hU2 hQ2,?_⟩
  intro H
  have HU := H.trans (Int.gcd_dvd_left U Q)
  have HQ := H.trans (Int.gcd_dvd_right U Q)
  rw [hUE,show w^3=w^2*w by ring,mul_dvd_mul_iff_left (pow_ne_zero _ hw)] at HU
  rw [hQE,show w^3=w^2*w by ring,mul_dvd_mul_iff_left (pow_ne_zero _ hw)] at HQ
  exact hNotPair ⟨HU,HQ⟩

/-- After an exact square of a prime is extracted from J, the
square J² shifts every dividend valuation by exactly four. -/
private theorem shift_four215 (k : ℕ) (hk : k.Prime) (J K W : ℤ)
    (hJ2 : (k:ℤ)^2∣J) (hJ3 : ¬(k:ℤ)^3∣J)
    (hEq : J^2*K=W) (n : ℕ) :
    ((k:ℤ)^n∣K ↔ (k:ℤ)^(n+4)∣W) := by
  letI : Fact k.Prime := ⟨hk⟩
  let w:ℤ:=k
  have hw : w≠0 := by dsimp [w];exact_mod_cast hk.ne_zero
  obtain ⟨j,hJ,hJN⟩ := exact_factor_exists211 w J 2 hJ2 hJ3
  have hJunit : ¬w∣j^2 := by
    intro H
    apply hJN
    have E := (ZMod.intCast_zmod_eq_zero_iff_dvd (j^2) k).mpr H
    push_cast at E
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd j k).mp
    by_contra H'
    exact (pow_ne_zero _ H') E
  have E : W=w^4*(j^2*K) := by rw [←hEq,hJ];ring
  change w^n∣K ↔ w^(n+4)∣W
  rw [E,pow_add,mul_comm (w^n) (w^4),mul_dvd_mul_iff_left (pow_ne_zero _ hw)]
  exact (prime_power_cancel211 k hk (j^2) K hJunit n).symm

/-- Five first-order factors give the forced fifth power. If any
one is divisible by a second power, a sixth power is forced. -/
private theorem five_factors215 (w a b c d e : ℤ)
    (ha : w∣a) (hb : w∣b) (hc : w∣c) (hd : w∣d) (he : w∣e) :
    w^5∣a*b*c*d*e := by
  obtain ⟨A,hA⟩:=ha
  obtain ⟨B,hB⟩:=hb
  obtain ⟨C,hC⟩:=hc
  obtain ⟨D,hD⟩:=hd
  obtain ⟨E,hE⟩:=he
  exact ⟨A*B*C*D*E,by rw [hA,hB,hC,hD,hE];ring⟩

private theorem six_factors215 (w a b c d e : ℤ)
    (ha : w∣a) (hb : w∣b) (hc : w∣c) (hd : w∣d) (he : w∣e)
    (hExtra : w^2∣a ∨ w^2∣b ∨ w^2∣c ∨ w^2∣d ∨ w^2∣e) :
    w^6∣a*b*c*d*e := by
  rcases hExtra with H|H|H|H|H
  · have h := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul H hb) hc) hd) he
    have E : w^2*w*w*w*w=w^6 := by ring
    rwa [E] at h
  · have h := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul ha H) hc) hd) he
    have E : w*w^2*w*w*w=w^6 := by ring
    rwa [E] at h
  · have h := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul ha hb) H) hd) he
    have E : w*w*w^2*w*w=w^6 := by ring
    rwa [E] at h
  · have h := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul ha hb) hc) H) he
    have E : w*w*w*w^2*w=w^6 := by ring
    rwa [E] at h
  · have h := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul ha hb) hc) hd) H
    have E : w*w*w*w*w^2=w^6 := by ring
    rwa [E] at h

/-- Exact valuation test on each complementary determinant quotient.
The extra factors can come from the determinant under consideration
(via its gcd content) or from either of the other determinants. -/
private def QuotientContent215 (w e c J R0 Lx Ly Lz dx lx : ℤ) : Prop :=
  (∀ K : ℤ,R0=lx*K → J^2*K=e*c*dx*Ly*Lz ∧
     ∀ n : ℕ, w^n∣K ↔ w^(n+4)∣e*c*dx*Ly*Lz) ∧
  w*lx∣R0 ∧
  ((w^2∣e ∨ w^2∣c ∨ w^2∣Lx ∨ w^2∣Ly ∨ w^2∣Lz) → w^2*lx∣R0)

private theorem quotient_content215 (k : ℕ) (hk : k.Prime)
    (e c J R0 Lx Ly Lz dx lx : ℤ)
    (hJ2 : (k:ℤ)^2∣J) (hJ3 : ¬(k:ℤ)^3∣J)
    (he : (k:ℤ)∣e) (hc : (k:ℤ)∣c) (hx : (k:ℤ)∣Lx)
    (hy : (k:ℤ)∣Ly) (hz : (k:ℤ)∣Lz)
    (hDx : dx=(Int.gcd Lx J:ℤ)) (hLx : Lx=dx*lx)
    (hlx : lx≠0) (hDiv : lx∣R0)
    (hProd : J^2*R0=e*c*Lx*Ly*Lz) :
    QuotientContent215 k e c J R0 Lx Ly Lz dx lx := by
  let w:ℤ:=k
  change (∀ K : ℤ,R0=lx*K → J^2*K=e*c*dx*Ly*Lz ∧
    ∀ n : ℕ,w^n∣K ↔ w^(n+4)∣e*c*dx*Ly*Lz) ∧
    w*lx∣R0 ∧
    ((w^2∣e ∨ w^2∣c ∨ w^2∣Lx ∨ w^2∣Ly ∨ w^2∣Lz) → w^2*lx∣R0)
  have hQ (K : ℤ) (hK : R0=lx*K) : J^2*K=e*c*dx*Ly*Lz := by
    rw [hK,hLx] at hProd
    have E : lx*(J^2*K-e*c*dx*Ly*Lz)=0 := by linear_combination hProd
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left hlx)
  have hP (K : ℤ) (hK : R0=lx*K) (n : ℕ) :
      w^n∣K ↔ w^(n+4)∣e*c*dx*Ly*Lz :=
    shift_four215 k hk J K _ hJ2 hJ3 (hQ K hK) n
  obtain ⟨K,hK⟩:=hDiv
  have hWJ : w∣J := (show w∣w^2 by exact ⟨w,by ring⟩).trans hJ2
  have hWdx : w∣dx := by rw [hDx];exact Int.dvd_coe_gcd hx hWJ
  have hK1 : w∣K := by
    have H := (hP K hK 1).mpr (five_factors215 w e c dx Ly Lz he hc hWdx hy hz)
    simpa only [pow_one] using H
  refine ⟨fun K' hK'=>⟨hQ K' hK',hP K' hK'⟩,?_,?_⟩
  · rw [hK,mul_comm w lx]
    exact mul_dvd_mul (dvd_refl _) hK1
  · intro hExtra
    have E : w^2∣e ∨ w^2∣c ∨ w^2∣dx ∨ w^2∣Ly ∨ w^2∣Lz := by
      rcases hExtra with H|H|H|H|H
      · exact Or.inl H
      · exact Or.inr (Or.inl H)
      · exact Or.inr (Or.inr (Or.inl (by rw [hDx];exact Int.dvd_coe_gcd H hJ2)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl H)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr H)))
    have hK2 := (hP K hK 2).mpr (six_factors215 w e c dx Ly Lz he hc hWdx hy hz E)
    rw [hK,mul_comm (w^2) lx]
    exact mul_dvd_mul (dvd_refl _) hK2

/-- Common stripping follows from divisibility of each scaled
primitive determinant. The quotient is shared, not three
independently changed resultant values. -/
private theorem simultaneous_strip215 (w R l m n : ℤ) (hw : w≠0)
    (hwL : w*l∣R) (hwM : w*m∣R) (hwN : w*n∣R) :
    ∃ S : ℤ,R=w*S ∧ l∣S ∧ m∣S ∧ n∣S := by
  have hW : w∣R := (dvd_mul_right w l).trans hwL
  obtain ⟨S,hS⟩:=hW
  rw [hS,mul_dvd_mul_iff_left hw] at hwL hwM hwN
  exact ⟨S,hS,hwL,hwM,hwN⟩


/-- A direct scale test needs no explicit quotient witness: it is
equivalent to the four-shift divisibility of the corresponding
complementary expression. -/
private theorem quotient_scale_iff215 (w e c J R0 Lx Ly Lz dx lx : ℤ)
    (hlx : lx≠0) (hDiv : lx∣R0)
    (hQ : QuotientContent215 w e c J R0 Lx Ly Lz dx lx) (n : ℕ) :
    w^n*lx∣R0 ↔ w^(n+4)∣e*c*dx*Ly*Lz := by
  obtain ⟨K,hK⟩:=hDiv
  have H := (hQ.1 K hK).2 n
  rw [hK,mul_comm (w^n) lx,mul_dvd_mul_iff_left hlx]
  exact H

/-- Exact, necessary and sufficient test for the common removable
power, valid for every exponent rather than just the first two. -/
private theorem joint_exact215 (w e c J R0 Lx Ly Lz dx dy dz lx ly lz : ℤ)
    (hw : w≠0) (hlx : lx≠0) (hly : ly≠0) (hlz : lz≠0)
    (hDivX : lx∣R0) (hDivY : ly∣R0) (hDivZ : lz∣R0)
    (qx : QuotientContent215 w e c J R0 Lx Ly Lz dx lx)
    (qy : QuotientContent215 w e c J R0 Ly Lx Lz dy ly)
    (qz : QuotientContent215 w e c J R0 Lz Lx Ly dz lz)
    (n : ℕ) :
    (∃ R1 : ℤ,R0=w^n*R1 ∧ lx∣R1 ∧ ly∣R1 ∧ lz∣R1) ↔
      (w^(n+4)∣e*c*dx*Ly*Lz ∧ w^(n+4)∣e*c*dy*Lx*Lz ∧
        w^(n+4)∣e*c*dz*Lx*Ly) := by
  have X := quotient_scale_iff215 w e c J R0 Lx Ly Lz dx lx hlx hDivX qx n
  have Y := quotient_scale_iff215 w e c J R0 Ly Lx Lz dy ly hly hDivY qy n
  have Z := quotient_scale_iff215 w e c J R0 Lz Lx Ly dz lz hlz hDivZ qz n
  rw [←X,←Y,←Z]
  constructor
  · rintro ⟨R1,hR,hX,hY,hZ⟩
    rw [hR]
    exact ⟨mul_dvd_mul (dvd_refl _) hX,mul_dvd_mul (dvd_refl _) hY,
      mul_dvd_mul (dvd_refl _) hZ⟩
  · rintro ⟨hX,hY,hZ⟩
    exact simultaneous_strip215 (w^n) R0 lx ly lz (pow_ne_zero _ hw) hX hY hZ


/-- A common exact-content certificate for a selected prime.
Each normalized determinant retains its own exact quotient test,
and an identical prime factor (or its square) is removed from
the reduced resultant even if a primitive divisor still carries
the same prime. -/
private def PrefixJoint215 (k : ℕ) (a b d g B C x y z : ℤ) : Prop :=
  let w:ℤ:=k
  let e:=b*d+g*a-2*b*g
  let h:=b*d-g*a
  let c:=2*b*g
  let t:=g*B-b*C
  let v:=b*C+g*B-c
  let U:=e*t+c*h
  let Q:=c^2-e*v
  let J:ℤ:=Int.gcd U Q
  let L (X : ℤ):=e*X^2-h*X+c
  (w^2∣J ∧ ¬w^3∣J) ∧
  ∀ R0 dx dy dz lx ly lz : ℤ,
    J^2*R0=e*c*L x*L y*L z →
    dx=(Int.gcd (L x) J:ℤ) → dy=(Int.gcd (L y) J:ℤ) →
    dz=(Int.gcd (L z) J:ℤ) →
    L x=dx*lx → L y=dy*ly → L z=dz*lz →
    lx≠0 → ly≠0 → lz≠0 →
    lx∣R0 → ly∣R0 → lz∣R0 →
    (∀ n : ℕ,w^n∣R0 ↔ w^(n+4)∣e*c*L x*L y*L z) ∧
    QuotientContent215 w e c J R0 (L x) (L y) (L z) dx lx ∧
    QuotientContent215 w e c J R0 (L y) (L x) (L z) dy ly ∧
    QuotientContent215 w e c J R0 (L z) (L x) (L y) dz lz ∧
    (∃ R1 : ℤ,R0=w*R1 ∧ lx∣R1 ∧ ly∣R1 ∧ lz∣R1) ∧
    ((w^2∣e ∨ w^2∣c ∨ w^2∣L x ∨ w^2∣L y ∨ w^2∣L z) →
      ∃ R2 : ℤ,R0=w^2*R2 ∧ lx∣R2 ∧ ly∣R2 ∧ lz∣R2) ∧
    (∀ n : ℕ, (∃ R1 : ℤ,R0=w^n*R1 ∧ lx∣R1 ∧ ly∣R1 ∧ lz∣R1) ↔
      (w^(n+4)∣e*c*dx*L y*L z ∧ w^(n+4)∣e*c*dy*L x*L z ∧
        w^(n+4)∣e*c*dz*L x*L y))

private theorem prefix_joint215 (k : ℕ) (a0 b d0 g0 B C0 x y z : ℤ)
    (hk : k.Prime) (hk2 : 2 < k)
    (hb : ¬(k:ℤ)∣b) (hd : ¬(k:ℤ)∣d0) (hB : ¬(k:ℤ)∣B)
    (hNon : ¬(k:ℤ)∣g0 ∨ ¬(k:ℤ)∣C0) :
    PrefixJoint215 k ((k:ℤ)*a0) b ((k:ℤ)*d0) ((k:ℤ)*g0) B ((k:ℤ)*C0) x y z := by
  let w:ℤ:=k
  let a:=w*a0
  let d:=w*d0
  let g:=w*g0
  let C:=w*C0
  let e:=b*d+g*a-2*b*g
  let h:=b*d-g*a
  let c:=2*b*g
  let t:=g*B-b*C
  let v:=b*C+g*B-c
  let U:=e*t+c*h
  let Q:=c^2-e*v
  let J:ℤ:=Int.gcd U Q
  let L (X : ℤ):=e*X^2-h*X+c
  change (w^2∣J ∧ ¬w^3∣J) ∧
    ∀ R0 dx dy dz lx ly lz : ℤ,
      J^2*R0=e*c*L x*L y*L z →
      dx=(Int.gcd (L x) J:ℤ) → dy=(Int.gcd (L y) J:ℤ) →
      dz=(Int.gcd (L z) J:ℤ) →
      L x=dx*lx → L y=dy*ly → L z=dz*lz →
      lx≠0 → ly≠0 → lz≠0 →
      lx∣R0 → ly∣R0 → lz∣R0 →
      (∀ n : ℕ,w^n∣R0 ↔ w^(n+4)∣e*c*L x*L y*L z) ∧
      QuotientContent215 w e c J R0 (L x) (L y) (L z) dx lx ∧
      QuotientContent215 w e c J R0 (L y) (L x) (L z) dy ly ∧
      QuotientContent215 w e c J R0 (L z) (L x) (L y) dz lz ∧
      (∃ R1 : ℤ,R0=w*R1 ∧ lx∣R1 ∧ ly∣R1 ∧ lz∣R1) ∧
      ((w^2∣e ∨ w^2∣c ∨ w^2∣L x ∨ w^2∣L y ∨ w^2∣L z) →
        ∃ R2 : ℤ,R0=w^2*R2 ∧ lx∣R2 ∧ ly∣R2 ∧ lz∣R2) ∧
      (∀ n : ℕ, (∃ R1 : ℤ,R0=w^n*R1 ∧ lx∣R1 ∧ ly∣R1 ∧ lz∣R1) ↔
        (w^(n+4)∣e*c*dx*L y*L z ∧ w^(n+4)∣e*c*dy*L x*L z ∧
          w^(n+4)∣e*c*dz*L x*L y))
  have hJ : w^2∣J ∧ ¬w^3∣J := selected_gcd_exact215 k a0 b d0 g0 B C0 hk hk2 hb hd hB hNon
  have hw : w≠0 := by dsimp [w];exact_mod_cast hk.ne_zero
  have he : w∣e := ⟨b*d0+w*g0*a0-2*b*g0,by dsimp [e,a,d,g];ring⟩
  have hc : w∣c := ⟨2*b*g0,by dsimp [c,g];ring⟩
  have hh : w∣h := ⟨b*d0-w*g0*a0,by dsimp [h,a,d,g];ring⟩
  have hL (X : ℤ) : w∣L X := by
    dsimp [L]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_left he _) (dvd_mul_of_dvd_left hh _)) hc
  refine ⟨hJ,?_⟩
  intro R0 dx dy dz lx ly lz hProd hDx hDy hDz hLx hLy hLz hNX hNY hNZ hDivX hDivY hDivZ
  have hProdY : J^2*R0=e*c*L y*L x*L z := by linear_combination hProd
  have hProdZ : J^2*R0=e*c*L z*L x*L y := by linear_combination hProd
  have qx := quotient_content215 k hk e c J R0 (L x) (L y) (L z) dx lx hJ.1 hJ.2
    he hc (hL x) (hL y) (hL z) hDx hLx hNX hDivX hProd
  have qy := quotient_content215 k hk e c J R0 (L y) (L x) (L z) dy ly hJ.1 hJ.2
    he hc (hL y) (hL x) (hL z) hDy hLy hNY hDivY hProdY
  have qz := quotient_content215 k hk e c J R0 (L z) (L x) (L y) dz lz hJ.1 hJ.2
    he hc (hL z) (hL x) (hL y) hDz hLz hNZ hDivZ hProdZ
  refine ⟨fun n=>shift_four215 k hk J R0 _ hJ.1 hJ.2 hProd n,qx,qy,qz,
    simultaneous_strip215 w R0 lx ly lz hw qx.2.1 qy.2.1 qz.2.1,?_,?_⟩
  · intro H
    have HY : w^2∣e ∨ w^2∣c ∨ w^2∣L y ∨ w^2∣L x ∨ w^2∣L z := by
      rcases H with H|H|H|H|H
      · exact Or.inl H
      · exact Or.inr (Or.inl H)
      · exact Or.inr (Or.inr (Or.inr (Or.inl H)))
      · exact Or.inr (Or.inr (Or.inl H))
      · exact Or.inr (Or.inr (Or.inr (Or.inr H)))
    have HZ : w^2∣e ∨ w^2∣c ∨ w^2∣L z ∨ w^2∣L x ∨ w^2∣L y := by
      rcases H with H|H|H|H|H
      · exact Or.inl H
      · exact Or.inr (Or.inl H)
      · exact Or.inr (Or.inr (Or.inr (Or.inl H)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr H)))
      · exact Or.inr (Or.inr (Or.inl H))
    exact simultaneous_strip215 (w^2) R0 lx ly lz (pow_ne_zero _ hw)
      (qx.2.2 H) (qy.2.2 HY) (qz.2.2 HZ)
  · intro n
    exact joint_exact215 w e c J R0 (L x) (L y) (L z) dx dy dz lx ly lz
      hw hNX hNY hNZ hDivX hDivY hDivZ qx qy qz n

/-- Prime-specific common stripping results can be combined with
arbitrary weights, because powers of distinct primes are coprime.
This is an exact simultaneous quotient, not independent sieving
of three determinant values. -/
theorem weighted_strip215 (S : Finset ℕ) (ν : ℕ → ℕ)
    (hP : ∀ k∈S,k.Prime) (R l m n : ℤ)
    (hl : l≠0) (hm : m≠0) (hn : n≠0)
    (hL : l∣R) (hM : m∣R) (hN : n∣R)
    (hEach : ∀ k∈S,(k:ℤ)^(ν k)*l∣R ∧ (k:ℤ)^(ν k)*m∣R ∧ (k:ℤ)^(ν k)*n∣R) :
    let W:=∏ k∈S, (k:ℤ)^(ν k)
    ∃ R1 : ℤ,R=W*R1 ∧ l∣R1 ∧ m∣R1 ∧ n∣R1 := by
  let W:=∏ k∈S, (k:ℤ)^(ν k)
  have hW : W≠0 := by
    dsimp [W]
    exact Finset.prod_ne_zero_iff.mpr (fun k hk=>pow_ne_zero _ (by exact_mod_cast (hP k hk).ne_zero))
  have hCop : Set.Pairwise (↑S : Set ℕ) (fun i j => IsCoprime ((i:ℤ)^(ν i)) ((j:ℤ)^(ν j))) := by
    intro i hi j hj hij
    have H : IsCoprime (i:ℤ) (j:ℤ) := by
      apply Int.isCoprime_iff_gcd_eq_one.mpr
      exact (Nat.coprime_primes (hP i hi) (hP j hj)).mpr hij
    exact (H.pow_left (m:=ν i)).pow_right (n:=ν j)
  have one (u : ℤ) (hu : u≠0) (hD : u∣R)
      (hScale : ∀ k∈S,(k:ℤ)^(ν k)*u∣R) : W*u∣R := by
    obtain ⟨K,hK⟩:=hD
    have hEachK : ∀ k∈S,(k:ℤ)^(ν k)∣K := by
      intro k hk
      have H := hScale k hk
      rw [hK,mul_comm ((k:ℤ)^(ν k)) u,mul_dvd_mul_iff_left hu] at H
      exact H
    have hWK : W∣K := Finset.prod_dvd_of_coprime hCop hEachK
    rw [hK,mul_comm W u]
    exact mul_dvd_mul (dvd_refl _) hWK
  exact simultaneous_strip215 W R l m n hW
    (one l hl hL fun k hk=>(hEach k hk).1)
    (one m hm hM fun k hk=>(hEach k hk).2.1)
    (one n hn hN fun k hk=>(hEach k hk).2.2)


/-- Independent exact prime-power tests also characterize the
common weighted product; both directions are formalized. -/
theorem weighted_strip_iff215 (S : Finset ℕ) (ν : ℕ → ℕ)
    (hP : ∀ k∈S,k.Prime) (R l m n : ℤ)
    (hl : l≠0) (hm : m≠0) (hn : n≠0)
    (hL : l∣R) (hM : m∣R) (hN : n∣R) :
    let W:=∏ k∈S, (k:ℤ)^(ν k)
    (∃ R1 : ℤ,R=W*R1 ∧ l∣R1 ∧ m∣R1 ∧ n∣R1) ↔
      ∀ k∈S,(k:ℤ)^(ν k)*l∣R ∧ (k:ℤ)^(ν k)*m∣R ∧ (k:ℤ)^(ν k)*n∣R := by
  change (∃ R1 : ℤ,R=(∏ k∈S, (k:ℤ)^(ν k))*R1 ∧ l∣R1 ∧ m∣R1 ∧ n∣R1) ↔ _
  constructor
  · rintro ⟨R1,hR,hL',hM',hN'⟩ k hk
    have H := Finset.dvd_prod_of_mem (fun k : ℕ=>(k:ℤ)^(ν k)) hk
    rw [hR]
    exact ⟨mul_dvd_mul H hL',mul_dvd_mul H hM',mul_dvd_mul H hN'⟩
  · exact weighted_strip215 S ν hP R l m n hl hm hn hL hM hN


/-- Divisibility of a scaled integer gcd is equivalent to
divisibility of both scaled inputs. This retains the common scale
without assuming it to be a unit. -/
private theorem scaled_gcd_dvd215 (w E a b : ℤ) :
    w∣E*(Int.gcd a b:ℤ) ↔ w∣E*a ∧ w∣E*b := by
  constructor
  · intro H
    exact ⟨H.trans (mul_dvd_mul_left _ (Int.gcd_dvd_left _ _)),
      H.trans (mul_dvd_mul_left _ (Int.gcd_dvd_right _ _))⟩
  · rintro ⟨ha,hb⟩
    rw [Int.gcd_eq_gcd_ab,mul_add]
    exact dvd_add (by simpa only [mul_assoc] using dvd_mul_of_dvd_left ha (Int.gcdA a b))
      (by simpa only [mul_assoc] using dvd_mul_of_dvd_left hb (Int.gcdB a b))

/-- The maximal common-resultant quotient admits a closed form in
the gcd of the three complementary pair products. This gives
a necessary and sufficient common removal test for ANY divisor,
not merely for the selected primes. -/
theorem exact_common_content215 (E J R0 lx ly lz w : ℤ)
    (hJ : J≠0) (hw : w≠0) (hlx : lx≠0) (hly : ly≠0) (hlz : lz≠0)
    (hX : lx∣R0) (hY : ly∣R0) (hZ : lz∣R0)
    (hProd : J^2*R0=E*lx*ly*lz) :
    let G:ℤ:=Int.gcd (ly*lz) (Int.gcd (lx*lz) (lx*ly):ℤ)
    (∃ R1 : ℤ,R0=w*R1 ∧ lx∣R1 ∧ ly∣R1 ∧ lz∣R1) ↔ J^2*w∣E*G := by
  let G:ℤ:=Int.gcd (ly*lz) (Int.gcd (lx*lz) (lx*ly):ℤ)
  change (∃ R1 : ℤ,R0=w*R1 ∧ lx∣R1 ∧ ly∣R1 ∧ lz∣R1) ↔ J^2*w∣E*G
  obtain ⟨X,hRX⟩:=hX
  obtain ⟨Y,hRY⟩:=hY
  obtain ⟨Z,hRZ⟩:=hZ
  have EX : J^2*X=E*(ly*lz) := by
    have H : lx*(J^2*X-E*(ly*lz))=0 := by
      rw [hRX] at hProd
      linear_combination hProd
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hlx)
  have EY : J^2*Y=E*(lx*lz) := by
    have H : ly*(J^2*Y-E*(lx*lz))=0 := by
      rw [hRY] at hProd
      linear_combination hProd
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hly)
  have EZ : J^2*Z=E*(lx*ly) := by
    have H : lz*(J^2*Z-E*(lx*ly))=0 := by
      rw [hRZ] at hProd
      linear_combination hProd
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hlz)
  have hSX : w*lx∣R0 ↔ J^2*w∣E*(ly*lz) := by
    rw [hRX,mul_comm w lx,mul_dvd_mul_iff_left hlx,←EX,mul_dvd_mul_iff_left (pow_ne_zero _ hJ)]
  have hSY : w*ly∣R0 ↔ J^2*w∣E*(lx*lz) := by
    rw [hRY,mul_comm w ly,mul_dvd_mul_iff_left hly,←EY,mul_dvd_mul_iff_left (pow_ne_zero _ hJ)]
  have hSZ : w*lz∣R0 ↔ J^2*w∣E*(lx*ly) := by
    rw [hRZ,mul_comm w lz,mul_dvd_mul_iff_left hlz,←EZ,mul_dvd_mul_iff_left (pow_ne_zero _ hJ)]
  dsimp only [G]
  rw [scaled_gcd_dvd215 (J^2*w) E (ly*lz) (Int.gcd (lx*lz) (lx*ly):ℤ),
    scaled_gcd_dvd215 (J^2*w) E (lx*lz) (lx*ly),←hSX,←hSY,←hSZ]
  constructor
  · rintro ⟨R1,hR,hL,hM,hN⟩
    rw [hR]
    exact ⟨mul_dvd_mul (dvd_refl _) hL,mul_dvd_mul (dvd_refl _) hM,
      mul_dvd_mul (dvd_refl _) hN⟩
  · rintro ⟨hL,hM,hN⟩
    exact simultaneous_strip215 w R0 lx ly lz hw hL hM hN

/-- The exact greatest common removable factor is the scaled gcd
of complementary products divided by J². It removes no primitive
factor, and every other removable nonzero divisor divides it. -/
theorem maximal_common_content215 (E J R0 lx ly lz : ℤ)
    (hE : 0<E) (hJ : J≠0) (hlx : 0<lx) (hly : 0<ly) (hlz : 0<lz)
    (hX : lx∣R0) (hY : ly∣R0) (hZ : lz∣R0)
    (hProd : J^2*R0=E*lx*ly*lz) :
    let G:ℤ:=Int.gcd (ly*lz) (Int.gcd (lx*lz) (lx*ly):ℤ)
    ∃ K : ℤ, 0<K ∧ J^2*K=E*G ∧
      (∃ R1 : ℤ,R0=K*R1 ∧ lx∣R1 ∧ ly∣R1 ∧ lz∣R1) ∧
      ∀ w : ℤ,w≠0 →
        ((∃ R1 : ℤ,R0=w*R1 ∧ lx∣R1 ∧ ly∣R1 ∧ lz∣R1) ↔ w∣K) := by
  let G:ℤ:=Int.gcd (ly*lz) (Int.gcd (lx*lz) (lx*ly):ℤ)
  have hG : 0<G := by
    have H := Int.gcd_pos_of_ne_zero_left (Int.gcd (lx*lz) (lx*ly):ℤ) (mul_pos hly hlz).ne'
    dsimp [G]
    exact_mod_cast H
  have hD : J^2∣E*G := by
    have HH := (exact_common_content215 E J R0 lx ly lz 1 hJ (by decide)
      hlx.ne' hly.ne' hlz.ne' hX hY hZ hProd).mp ⟨R0,by ring,hX,hY,hZ⟩
    simpa [G] using HH
  obtain ⟨K,hK⟩:=hD
  have hK0 : 0<K := by
    by_contra! H
    have J' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg J) H
    have E' := mul_pos hE hG
    linarith only[J',E',hK]
  refine ⟨K,hK0,hK.symm,?_,?_⟩
  · exact (exact_common_content215 E J R0 lx ly lz K hJ hK0.ne'
      hlx.ne' hly.ne' hlz.ne' hX hY hZ hProd).mpr (by change J^2*K∣E*G;rw [hK])
  · intro w hw
    have H := exact_common_content215 E J R0 lx ly lz w hJ hw
      hlx.ne' hly.ne' hlz.ne' hX hY hZ hProd
    change (∃ R1 : ℤ,R0=w*R1 ∧ lx∣R1 ∧ ly∣R1 ∧ lz∣R1) ↔ J^2*w∣E*G at H
    rw [hK,mul_dvd_mul_iff_left (pow_ne_zero _ hJ)] at H
    exact H


/-- For every omitted triple, the selected prime support is an exact
sieve on the resulting divisors. Distinct p,q never divide C, so
the sieve is unconditional at these two distinguished primes. -/
private def PrefixRules213 (S : Finset ℕ) (r p q B : ℕ) : Prop :=
  ∀ (V : Finset ℕ) (x y z : ℕ), V⊆S → 3 ≤ x → x < y → y < z →
    S\V={x,y,z} →
    let a : ℤ := ((r-1)*(p*q)*pProd174 V : ℕ)
    let b : ℤ := (beta154 r p q*pMinus174 V : ℕ)
    let d : ℤ := ((r^2+r+1)*(p*q)^2*pProd174 V : ℕ)
    let g : ℤ := (gamma154 r p q*pPlus174 V : ℕ)
    ∀ k∈insert p (insert q V), k.Prime ∧ r < k ∧
      ((k:ℤ)∣(sigmaCarrier154 r:ℤ) ↔
        (k:ℤ)∣g ∨ (k:ℤ)∣(x:ℤ)+1 ∨ (k:ℤ)∣(y:ℤ)+1 ∨ (k:ℤ)∣(z:ℤ)+1) ∧
      (k=p ∨ k=q → ¬(k:ℤ)∣(sigmaCarrier154 r:ℤ)) ∧
      (∀ X∈({x,y,z}:Finset ℕ), PrefixPrime213 k a b d g B (sigmaCarrier154 r) X) ∧
      (¬(k:ℤ)∣(sigmaCarrier154 r:ℤ) →
        let e:=b*d+g*a-2*b*g
        let h:=b*d-g*a
        let c:=2*b*g
        ∀ X∈({x,y,z}:Finset ℕ), ∃ n : ℕ, 2 ≤ n ∧ 2*n < k ∧
          (k:ℤ)∣e*(X:ℤ)^2-h*X+c-c*(1-(n:ℤ)^2)) ∧
      ((k:ℤ)∣g → ∃ a0 d0 g0 : ℤ,
        a=(k:ℤ)*a0 ∧ d=(k:ℤ)*d0 ∧ g=(k:ℤ)*g0 ∧ ¬(k:ℤ)∣d0 ∧
        (∀ X∈({x,y,z}:Finset ℕ), PrefixLift213 k a0 b d0 g0 X) ∧
        PrefixJoint215 k a b d g B (sigmaCarrier154 r) x y z ∧
        ((k:ℤ)^2∣g → ∃ g2 C0 : ℤ,
          g=(k:ℤ)^2*g2 ∧ (sigmaCarrier154 r:ℤ)=(k:ℤ)*C0 ∧ ¬(k:ℤ)∣C0 ∧
          (∀ X∈({x,y,z}:Finset ℕ), HeavyContent213 k a0 b d0 g2 B C0 X) ∧
          HeavyResultant213 k a0 b d0 g2 B C0 x y z))

private theorem prefix_rules213 {r p q m B : ℕ}
    (hR : 4096 ≤ r) (hp : p.Prime) (hq : q.Prime)
    (hrp : r < p) (hpq : p < q) (hm : m≠0)
    (hcp : p.Coprime m) (hcq : q.Coprime m)
    (he : ∀ t∈m.primeFactors,m.factorization t=1)
    (hB : 0 < B) (hBr : B < r) (hBM : B*(p*q)=carrier152 r)
    (hPh : (r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hSi : gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r) :
    PrefixRules213 m.primeFactors r p q B := by
  let S:=m.primeFactors
  have hAll := cofactor_above213 hR hrp hpq hm hBr he hPh
  have hPC : ¬p∣sigmaCarrier154 r := by
    intro H
    have H' : p∣carrier152 r := by rw [←hBM];exact dvd_mul_of_dvd_right (dvd_mul_right p q) _
    have J := (Nat.dvd_gcd H' H).trans (carrier_sigma_gcd213 r (by omega))
    have L := Nat.le_of_dvd (by decide : 0 < 348) J
    omega
  have hQC : ¬q∣sigmaCarrier154 r := by
    intro H
    have H' : q∣carrier152 r := by rw [←hBM];exact dvd_mul_of_dvd_right (dvd_mul_left q p) _
    have J := (Nat.dvd_gcd H' H).trans (carrier_sigma_gcd213 r (by omega))
    have L := Nat.le_of_dvd (by decide : 0 < 348) J
    omega
  obtain ⟨hMP,hMS⟩:=squarefree_moments154 hm he
  have hPP:=product156 hm he
  change m.totient=pMinus174 S at hMP
  change σ 1 m=pPlus174 S at hMS
  change pProd174 S=m at hPP
  intro V x y z hV hx hxy hyz hXYZ
  let W:=S\V
  let aN:=(r-1)*(p*q)*pProd174 V
  let bN:=beta154 r p q*pMinus174 V
  let dN:=(r^2+r+1)*(p*q)^2*pProd174 V
  let gN:=gamma154 r p q*pPlus174 V
  let a:ℤ:=aN
  let b:ℤ:=bN
  let d:ℤ:=dN
  let g:ℤ:=gN
  let C:ℤ:=sigmaCarrier154 r
  change ∀ k∈insert p (insert q V), k.Prime ∧ r < k ∧
    ((k:ℤ)∣C ↔ (k:ℤ)∣g ∨ (k:ℤ)∣(x:ℤ)+1 ∨ (k:ℤ)∣(y:ℤ)+1 ∨ (k:ℤ)∣(z:ℤ)+1) ∧
    (k=p ∨ k=q → ¬(k:ℤ)∣C) ∧
    (∀ X∈({x,y,z}:Finset ℕ), PrefixPrime213 k a b d g B C X) ∧
    (¬(k:ℤ)∣C →
      let e:=b*d+g*a-2*b*g
      let h:=b*d-g*a
      let c:=2*b*g
      ∀ X∈({x,y,z}:Finset ℕ), ∃ n : ℕ, 2 ≤ n ∧ 2*n < k ∧
        (k:ℤ)∣e*(X:ℤ)^2-h*X+c-c*(1-(n:ℤ)^2)) ∧
    ((k:ℤ)∣g → ∃ a0 d0 g0 : ℤ,
      a=(k:ℤ)*a0 ∧ d=(k:ℤ)*d0 ∧ g=(k:ℤ)*g0 ∧ ¬(k:ℤ)∣d0 ∧
      (∀ X∈({x,y,z}:Finset ℕ), PrefixLift213 k a0 b d0 g0 X) ∧
      PrefixJoint215 k a b d g B C x y z ∧
      ((k:ℤ)^2∣g → ∃ g2 C0 : ℤ,
        g=(k:ℤ)^2*g2 ∧ C=(k:ℤ)*C0 ∧ ¬(k:ℤ)∣C0 ∧
        (∀ X∈({x,y,z}:Finset ℕ), HeavyContent213 k a0 b d0 g2 B C0 X) ∧
        HeavyResultant213 k a0 b d0 g2 B C0 x y z))
  have hUnion : V∪W=S := Finset.union_sdiff_of_subset hV
  have hDis : Disjoint V W := Finset.disjoint_sdiff
  have hProd : pProd174 S=pProd174 V*pProd174 W := by
    calc
      _=pProd174 (V∪W):=congrArg pProd174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hMinus : pMinus174 S=pMinus174 V*pMinus174 W := by
    calc
      _=pMinus174 (V∪W):=congrArg pMinus174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hPlus : pPlus174 S=pPlus174 V*pPlus174 W := by
    calc
      _=pPlus174 (V∪W):=congrArg pPlus174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hPhiN : aN*pProd174 W=bN*pMinus174 W+B := by
    rw [hMP,←hPP,hProd,hMinus] at hPh
    dsimp [aN,bN]
    nlinarith only[hPh]
  have hSigN : gN*pPlus174 W=dN*pProd174 W+sigmaCarrier154 r := by
    rw [hMS,←hPP,hProd,hPlus] at hSi
    dsimp [dN,gN]
    nlinarith only[hSi]
  have hxnot : x∉({y,z}:Finset ℕ) := by simp [hxy.ne,(hxy.trans hyz).ne]
  have hynot : y∉({z}:Finset ℕ) := by simpa using hyz.ne
  change W={x,y,z} at hXYZ
  rw [hXYZ] at hPhiN hSigN
  simp only [pProd174,pMinus174,pPlus174,Finset.prod_insert hxnot,
    Finset.prod_insert hynot,Finset.prod_singleton] at hPhiN hSigN
  zify [show 1 ≤ x by omega,show 1 ≤ y by omega,show 1 ≤ z by omega] at hPhiN hSigN
  have hPhi : a*((x:ℤ)*y*z)=b*(((x:ℤ)-1)*((y:ℤ)-1)*((z:ℤ)-1))+B := by
    simpa only [a,b,mul_assoc] using hPhiN
  have hSig : g*(((x:ℤ)+1)*((y:ℤ)+1)*((z:ℤ)+1))=d*((x:ℤ)*y*z)+C := by
    simpa only [g,d,C,mul_assoc] using hSigN
  intro k hkV
  have hCases : k=p ∨ k=q ∨ k∈V := by
    simpa only [Finset.mem_insert] using hkV
  have hk : k.Prime := by
    rcases hCases with h|h|h
    · simpa [h] using hp
    · simpa [h] using hq
    · exact Nat.prime_of_mem_primeFactors (hV h)
  have hkr : r < k := by
    rcases hCases with h|h|h
    · omega
    · omega
    · exact hAll _ (hV h)
  have hW : k∣p*q ∨ k∣pProd174 V := by
    rcases hCases with h|h|h
    · left;rw [h];exact dvd_mul_right _ _
    · left;rw [h];exact dvd_mul_left _ _
    · right;exact Finset.dvd_prod_of_mem _ h
  have ha : (k:ℤ)∣a := by
    have H : k∣aN := by
      dsimp [aN]
      rcases hW with H|H
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right H _) _
      · exact dvd_mul_of_dvd_right H _
    change (k:ℤ)∣(aN:ℤ)
    exact_mod_cast H
  have hd : (k:ℤ)∣d := by
    have H : k∣dN := by
      dsimp [dN]
      rcases hW with H|H
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (H.trans (dvd_pow_self _ (by decide))) _) _
      · exact dvd_mul_of_dvd_right H _
    change (k:ℤ)∣(dN:ℤ)
    exact_mod_cast H
  have hNB : ¬(k:ℤ)∣(B:ℤ) := by
    intro H
    have H' : k∣B := by exact_mod_cast H
    exact (not_le_of_gt (show B < k by omega)) (Nat.le_of_dvd hB H')
  obtain ⟨hNb,hNx,hNy,hNz,hC⟩:=prefix_moment213 k a b d g B C x y z hk ha hd hNB hPhi hSig
  have hNoC : k=p ∨ k=q → ¬(k:ℤ)∣C := by
    intro h
    rcases h with h|h
    · subst k
      change ¬(p:ℤ)∣(sigmaCarrier154 r:ℤ)
      exact_mod_cast hPC
    · subst k
      change ¬(q:ℤ)∣(sigmaCarrier154 r:ℤ)
      exact_mod_cast hQC
  have hAvoid : ∀ X∈({x,y,z}:Finset ℕ), ¬(k:ℤ)∣(X:ℤ) ∧ ¬(k:ℤ)∣(X:ℤ)-1 := by
    intro X hX
    have hXW : X∈W := by rwa [hXYZ]
    have hXS : X∈m.primeFactors := (Finset.mem_sdiff.mp hXW).1
    have hXV : X∉V := (Finset.mem_sdiff.mp hXW).2
    have hXp := Nat.prime_of_mem_primeFactors hXS
    have hNe : k≠X := by
      intro H
      rcases hCases with E|E|E
      · have D : p∣m := by rw [←E,H];exact Nat.dvd_of_mem_primeFactors hXS
        exact (hp.coprime_iff_not_dvd.mp hcp) D
      · have D : q∣m := by rw [←E,H];exact Nat.dvd_of_mem_primeFactors hXS
        exact (hq.coprime_iff_not_dvd.mp hcq) D
      · exact hXV (H ▸ E)
    have hNX : ¬(k:ℤ)∣(X:ℤ) := by
      intro H
      have H' : k∣X := by exact_mod_cast H
      rcases (Nat.dvd_prime hXp).mp H' with E|E
      · have := hk.two_le;omega
      · exact hNe E
    have hNXm : ¬(k:ℤ)∣(X:ℤ)-1 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hX
      rcases hX with E|E|E
      · simpa [E] using hNx
      · simpa [E] using hNy
      · simpa [E] using hNz
    exact ⟨hNX,hNXm⟩
  have hEach : ∀ X∈({x,y,z}:Finset ℕ), PrefixPrime213 k a b d g B C X := by
    intro X hX
    obtain ⟨hNX,hNXm⟩:=hAvoid X hX
    exact prefix_prime213 k a b d g B C X hk (by omega) ha hd hNb hNB hNX hNXm
  refine ⟨hk,hkr,hC,hNoC,hEach,?_,?_⟩
  · intro hNC
    dsimp only
    intro X hX
    letI : Fact k.Prime := ⟨hk⟩
    have hNXp : ¬(k:ℤ)∣(X:ℤ)+1 := by
      intro H
      apply hNC
      apply hC.mpr
      simp only [Finset.mem_insert,Finset.mem_singleton] at hX
      rcases hX with E|E|E
      · exact Or.inr (Or.inl (by simpa [E] using H))
      · exact Or.inr (Or.inr (Or.inl (by simpa [E] using H)))
      · exact Or.inr (Or.inr (Or.inr (by simpa [E] using H)))
    obtain ⟨hNX,hNXm⟩:=hAvoid X hX
    have Z0 : (X:ZMod k)≠0 := by
      intro H
      exact hNX ((ZMod.intCast_zmod_eq_zero_iff_dvd (X:ℤ) k).mp (by exact_mod_cast H))
    have Z1 : (X:ZMod k)≠1 := by
      intro H
      apply hNXm
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((X:ℤ)-1) k).mp
      push_cast
      rw [H]
      ring
    have ZN : (X:ZMod k)≠-1 := by
      intro H
      apply hNXp
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((X:ℤ)+1) k).mp
      push_cast
      rw [H]
      ring
    obtain ⟨n,hn,hnk,hEq⟩:=short_residue213 k hk (by omega) (X:ZMod k) Z0 Z1 ZN
    let e:=b*d+g*a-2*b*g
    let h:=b*d-g*a
    let c:=2*b*g
    let L:=e*(X:ℤ)^2-h*X+c
    have H : (k:ℤ)∣L-c*(1-(X:ℤ)^2) := (hEach X hX).2.2.2.2.1
    have Z := (ZMod.intCast_zmod_eq_zero_iff_dvd (L-c*(1-(X:ℤ)^2)) k).mpr H
    push_cast at Z
    refine ⟨n,hn,hnk,?_⟩
    change (k:ℤ)∣L-c*(1-(n:ℤ)^2)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp
    push_cast
    rw [hEq]
    exact Z
  · intro hg
    have hKC : (k:ℤ)∣C := hC.mpr (Or.inl hg)
    have hKV : k∈V := by
      rcases hCases with H|H|H
      · exact False.elim (hNoC (Or.inl H) hKC)
      · exact False.elim (hNoC (Or.inr H) hKC)
      · exact H
    have hKCN : k∣sigmaCarrier154 r := by change (k:ℤ)∣(sigmaCarrier154 r:ℤ) at hKC; exact_mod_cast hKC
    have hND : ¬(k:ℤ)^2∣d := prefix_d_exact213 V hR hp hq hcp hcq hm he hk hkr (hV hKV) hV hKCN
    obtain ⟨a0,ha0⟩:=ha
    obtain ⟨d0,hd0⟩:=hd
    obtain ⟨g0,hg0⟩:=hg
    have hND0 : ¬(k:ℤ)∣d0 := by
      intro H
      apply hND
      rw [hd0,pow_two]
      exact mul_dvd_mul (dvd_refl _) H
    obtain ⟨C0,hC0⟩:=hKC
    have hNon : ¬(k:ℤ)∣g0 ∨ ¬(k:ℤ)∣C0 := by
      by_cases hg0D : (k:ℤ)∣g0
      · right
        have hg2 : (k:ℤ)^2∣g := by
          rw [hg0,pow_two]
          exact mul_dvd_mul (dvd_refl _) hg0D
        have hNC2 := heavy_carrier213 k d g C x y z hk hND hg2
          (hAvoid x (by simp)).1 (hAvoid y (by simp)).1 (hAvoid z (by simp)).1 hSig
        intro H
        apply hNC2
        rw [hC0,pow_two]
        exact mul_dvd_mul (dvd_refl _) H
      · exact Or.inl hg0D
    refine ⟨a0,d0,g0,ha0,hd0,hg0,hND0,?_,?_,?_⟩
    · intro X hX
      exact prefix_lift213 k a0 b d0 g0 X hk hNb (hAvoid X hX).2
    · rw [ha0,hd0,hg0,hC0]
      exact prefix_joint215 k a0 b d0 g0 B C0 x y z hk (by omega) hNb hND0 hNB hNon
    · intro hg2
      have hNC2 := heavy_carrier213 k d g C x y z hk hND hg2
        (hAvoid x (by simp)).1 (hAvoid y (by simp)).1 (hAvoid z (by simp)).1 hSig
      obtain ⟨g2,hg2E⟩:=hg2
      have hNC0 : ¬(k:ℤ)∣C0 := by
        intro H
        apply hNC2
        rw [hC0,pow_two]
        exact mul_dvd_mul (dvd_refl _) H
      have hHeavy : ∀ X∈({x,y,z}:Finset ℕ),HeavyContent213 k a0 b d0 g2 B C0 X := by
        intro X hX
        obtain ⟨hNX,hNXm⟩:=hAvoid X hX
        exact heavy_content213 k a0 b d0 g2 B C0 X hk (by omega) hNb hND0 hNB hNC0 hNX hNXm
      exact ⟨g2,C0,hg2E,hC0,hNC0,hHeavy,heavy_resultant213 k hk a0 b d0 g2 B C0 x y z
        (hHeavy x (by simp)) (hHeavy y (by simp)) (hHeavy z (by simp))⟩


/-- Every actual triple has a maximal common content certificate
even when no selected prime divides g. The formula determines
the greatest removable factor of the primitive resultant exactly. -/
private theorem gcd_gap216 (a b c X Y Z : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (hXY : a.gcd b ∣ X) (hXZ : a.gcd c ∣ Y) (hYZ : b.gcd c ∣ Z) :
    (Nat.gcd (b*c) (Nat.gcd (a*c) (a*b)))*Nat.gcd X (Nat.gcd Y Z) ∣ X*Y*Z := by
  have ga : a.gcd b ≠ 0 := (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)).ne'
  have gb : a.gcd c ≠ 0 := (Nat.gcd_pos_of_pos_left c (Nat.pos_of_ne_zero ha)).ne'
  have gc : b.gcd c ≠ 0 := (Nat.gcd_pos_of_pos_left c (Nat.pos_of_ne_zero hb)).ne'
  have gd : Nat.gcd (a*c) (a*b) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hc))).ne'
  have ge : Nat.gcd (b*c) (Nat.gcd (a*c) (a*b)) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hc))).ne'
  have gf : Y.gcd Z ≠ 0 := (Nat.gcd_pos_of_pos_left Z (Nat.pos_of_ne_zero hY)).ne'
  have gg : X.gcd (Y.gcd Z) ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hX)).ne'
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero ge gg) (mul_ne_zero (mul_ne_zero hX hY) hZ)).mp
  intro p
  have h1 := (Nat.factorization_le_iff_dvd ga hX).mpr hXY p
  have h2 := (Nat.factorization_le_iff_dvd gb hY).mpr hXZ p
  have h3 := (Nat.factorization_le_iff_dvd gc hZ).mpr hYZ p
  rw [Nat.factorization_gcd ha hb] at h1
  rw [Nat.factorization_gcd ha hc] at h2
  rw [Nat.factorization_gcd hb hc] at h3
  rw [Nat.factorization_mul ge gg, Nat.factorization_gcd (mul_ne_zero hb hc) gd,
    Nat.factorization_gcd (mul_ne_zero ha hc) (mul_ne_zero ha hb), Nat.factorization_gcd hX gf,
    Nat.factorization_gcd hY hZ, Nat.factorization_mul hb hc, Nat.factorization_mul ha hc,
    Nat.factorization_mul ha hb, Nat.factorization_mul (mul_ne_zero hX hY) hZ,
    Nat.factorization_mul hX hY]
  simp only [Finsupp.add_apply,Finsupp.inf_apply] at *
  omega

private theorem int_gcd_gap216 (a b c X Y Z : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (hXY : (Int.gcd a b : ℤ) ∣ X) (hXZ : (Int.gcd a c : ℤ) ∣ Y)
    (hYZ : (Int.gcd b c : ℤ) ∣ Z) :
    (Int.gcd (b*c) (Int.gcd (a*c) (a*b):ℤ):ℤ)*(Int.gcd X (Int.gcd Y Z:ℤ):ℤ) ∣ X*Y*Z := by
  lift a to ℕ using ha.le
  lift b to ℕ using hb.le
  lift c to ℕ using hc.le
  lift X to ℕ using hX.le
  lift Y to ℕ using hY.le
  lift Z to ℕ using hZ.le
  simp only [Int.gcd_natCast_natCast, ← Int.natCast_mul] at *
  exact_mod_cast gcd_gap216 a b c X Y Z (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by exact_mod_cast hXY)
    (by exact_mod_cast hXZ) (by exact_mod_cast hYZ)


private def MaximalCertificate215 (e h c U Q R x y z : ℤ) : Prop :=
  let L (X : ℤ):=e*X^2-h*X+c
  ∃ J R0 dx dy dz lx ly lz K : ℤ,
    J=(Int.gcd U Q:ℤ) ∧ 0 < J ∧ R=J^2*R0 ∧ 0 < R0 ∧
    dx=(Int.gcd (L x) J:ℤ) ∧ dy=(Int.gcd (L y) J:ℤ) ∧ dz=(Int.gcd (L z) J:ℤ) ∧
    L x=dx*lx ∧ L y=dy*ly ∧ L z=dz*lz ∧ 0 < lx ∧ 0 < ly ∧ 0 < lz ∧
    0 < K ∧ J^2*K=e*c*dx*dy*dz*(Int.gcd (ly*lz) (Int.gcd (lx*lz) (lx*ly):ℤ):ℤ) ∧
    (∃ R1 : ℤ,R0=K*R1 ∧ lx∣R1 ∧ ly∣R1 ∧ lz∣R1) ∧
    (∀ w : ℤ,w ≠ 0 → ((∃ R1 : ℤ,R0=w*R1 ∧ lx∣R1 ∧ ly∣R1 ∧ lz∣R1) ↔ w∣K)) ∧
    J^2*K*(Int.gcd (y-x) (Int.gcd (z-x) (z-y):ℤ):ℤ) ∣ e*c*dx*dy*dz*(y-x)*(z-x)*(z-y)

private theorem maximal_certificate215 (e h c U Q R x y z : ℤ)
    (hxy : x < y) (hyz : y < z)
    (he : 0 < e) (hc : 0 < c)
    (hx : 0 < e*x^2-h*x+c) (hy : 0 < e*y^2-h*y+c) (hz : 0 < e*z^2-h*z+c)
    (hProd : R=e*c*(e*x^2-h*x+c)*(e*y^2-h*y+c)*(e*z^2-h*z+c))
    (hPrim : PrimitiveTriple209 e h c U Q R x y z) :
    MaximalCertificate215 e h c U Q R x y z := by
  obtain ⟨J,u,q,R0,dx,dy,dz,lx,ly,lz,hJ,hJpos,_,_,_,_,_,_,hR0,hRJ,
    hDx,hDy,hDz,hLx,hLy,hLz,hlx,hly,hlz,_,_,_,hDivX,hDivY,hDivZ,_,_,_,hGapXY,hGapXZ,hGapYZ,_⟩:=hPrim
  have hDxp : 0 < dx := by
    rw [hDx]
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left J hx.ne')
  have hDyp : 0 < dy := by
    rw [hDy]
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left J hy.ne')
  have hDzp : 0 < dz := by
    rw [hDz]
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left J hz.ne')
  let E:=e*c*dx*dy*dz
  have hE : 0 < E := mul_pos (mul_pos (mul_pos (mul_pos he hc) hDxp) hDyp) hDzp
  have hProd' : J^2*R0=E*lx*ly*lz := by
    rw [hLx,hLy,hLz,hRJ] at hProd
    dsimp [E]
    linear_combination hProd
  obtain ⟨K,hK,hKB,hRemove,hExact⟩ := maximal_common_content215 E J R0 lx ly lz
    hE hJpos.ne' hlx hly hlz hDivX hDivY hDivZ hProd'
  refine ⟨J,R0,dx,dy,dz,lx,ly,lz,K,hJ,hJpos,hRJ,hR0,hDx,hDy,hDz,
    hLx,hLy,hLz,hlx,hly,hlz,hK,hKB,hRemove,hExact,?_⟩
  have H := int_gcd_gap216 lx ly lz (y-x) (z-x) (z-y)
    hlx hly hlz (by omega) (by omega) (by omega) hGapXY hGapXZ hGapYZ
  obtain ⟨k,hk⟩:=H
  change J^2*K=E*(Int.gcd (ly*lz) (Int.gcd (lx*lz) (lx*ly):ℤ):ℤ) at hKB
  change J^2*K*(Int.gcd (y-x) (Int.gcd (z-x) (z-y):ℤ):ℤ) ∣ E*(y-x)*(z-x)*(z-y)
  refine ⟨k,?_⟩
  rw [hKB]
  linear_combination E*hk

private def MaximalRules215 (S : Finset ℕ) (A β B D γ C : ℕ) : Prop :=
  ∀ (V : Finset ℕ) (x y z : ℕ), V⊆S → 3 ≤ x → x < y → y < z →
    S\V={x,y,z} →
    let a : ℤ := (A*pProd174 V:ℕ)
    let b : ℤ := (β*pMinus174 V:ℕ)
    let d : ℤ := (D*pProd174 V:ℕ)
    let g : ℤ := (γ*pPlus174 V:ℕ)
    let e:=b*d+g*a-2*b*g
    let h:=b*d-g*a
    let c:=2*b*g
    let t:=g*(B:ℤ)-b*(C:ℤ)
    let v:=b*(C:ℤ)+g*(B:ℤ)-c
    let U:=e*t+c*h
    let Q:=c^2-e*v
    let R:=e*Q^2-h*Q*U+c*U^2
    MaximalCertificate215 e h c U Q R x y z

private theorem maximal_rules215 (S : Finset ℕ) (A β B D γ C : ℕ)
    (hRules : TripleRules205 S A β B D γ C) :
    MaximalRules215 S A β B D γ C := by
  intro V x y z hV hx hxy hyz hXYZ
  let a:ℤ:=(A*pProd174 V:ℕ)
  let b:ℤ:=(β*pMinus174 V:ℕ)
  let d:ℤ:=(D*pProd174 V:ℕ)
  let g:ℤ:=(γ*pPlus174 V:ℕ)
  let e:=b*d+g*a-2*b*g
  let h:=b*d-g*a
  let c:=2*b*g
  let t:=g*(B:ℤ)-b*(C:ℤ)
  let v:=b*(C:ℤ)+g*(B:ℤ)-c
  let U:=e*t+c*h
  let Q:=c^2-e*v
  let R:=e*Q^2-h*Q*U+c*U^2
  let L (X : ℤ):=e*X^2-h*X+c
  change MaximalCertificate215 e h c U Q R x y z
  have hCert := hRules V x y z hV hx hxy hyz hXYZ
  change 0 < e ∧ 0 < U ∧ U < Q ∧ 0 < R ∧ 0 < L x ∧ L x∣R ∧
    L x∣U*x-Q ∧ L y∣R ∧ L z∣R ∧ L x < L y ∧ L y < L z ∧
    R=e*c*L x*L y*L z ∧ e*c*(L x)^3 < R ∧ R < e*c*(L z)^3 ∧
    PrimitiveTriple209 e h c U Q R x y z ∧ _ at hCert
  obtain ⟨he,_,_,hR,hLx,_,_,_,_,hXY,hYZ,hProd,_,_,hPrim,_⟩:=hCert
  have hLy := hLx.trans hXY
  have hLz := hLy.trans hYZ
  have hc : 0 < c := by
    by_contra! H
    have H1 := mul_nonpos_of_nonneg_of_nonpos he.le H
    have H2 := mul_nonpos_of_nonpos_of_nonneg H1 hLx.le
    have H3 := mul_nonpos_of_nonpos_of_nonneg H2 hLy.le
    have H4 := mul_nonpos_of_nonpos_of_nonneg H3 hLz.le
    linarith only[H4,hProd,hR]
  exact maximal_certificate215 e h c U Q R x y z (by exact_mod_cast hxy) (by exact_mod_cast hyz) he hc hLx hLy hLz hProd hPrim


/-- For a fixed residual B with 0 < B < b, the normalized
totient moment is strictly increasing in each coordinate >=2.
This prevents comparable distinct ordered completions. -/
private def normalized231 (b B x y z : ℤ) : ℚ :=
  ((b*((x-1)*(y-1)*(z-1))+B:ℤ):ℚ)/((x*y*z:ℤ):ℚ)

private theorem normalized_swap12_231 (b B x y z : ℤ) :
    normalized231 b B x y z=normalized231 b B y x z := by
  unfold normalized231
  congr 1 <;> push_cast <;> ring

private theorem normalized_swap13_231 (b B x y z : ℤ) :
    normalized231 b B x y z=normalized231 b B z y x := by
  unfold normalized231
  congr 1 <;> push_cast <;> ring

private theorem normalized_first231 {b B x X y z : ℤ}
    (hB0:0 < B)(hB:B < b)(hx:2 ≤ x)(hX:x < X)
    (hy:2 ≤ y)(hz:2 ≤ z) :
    normalized231 b B x y z < normalized231 b B X y z := by
  have hb:0 < b:=by omega
  have hx0:0 < x:=by omega
  have hX0:0 < X:=by omega
  have hy0:0 < y:=by omega
  have hz0:0 < z:=by omega
  have hyz:1 ≤ (y-1)*(z-1):=by
    have H:=mul_le_mul (show (1:ℤ) ≤ y-1 by omega)
      (show (1:ℤ) ≤ z-1 by omega) (by decide) (by omega)
    simpa using H
  have hK:0 < b*(y-1)*(z-1)-B:=by
    have H:=mul_le_mul_of_nonneg_left hyz hb.le
    nlinarith only[H,hB]
  have hPos:=mul_pos (mul_pos (mul_pos (sub_pos.mpr hX) hy0) hz0) hK
  have hCross:(b*((x-1)*(y-1)*(z-1))+B)*(X*y*z) <
      (b*((X-1)*(y-1)*(z-1))+B)*(x*y*z):=by
    have E:(b*((X-1)*(y-1)*(z-1))+B)*(x*y*z)-
        (b*((x-1)*(y-1)*(z-1))+B)*(X*y*z)=
        (X-x)*y*z*(b*(y-1)*(z-1)-B):=by ring
    linarith only[E,hPos]
  unfold normalized231
  apply (div_lt_div_iff₀ (by exact_mod_cast mul_pos (mul_pos hx0 hy0) hz0)
    (by exact_mod_cast mul_pos (mul_pos hX0 hy0) hz0)).mpr
  exact_mod_cast hCross

private theorem normalized_first_le231 {b B x X y z : ℤ}
    (hB0:0 < B)(hB:B < b)(hx:2 ≤ x)(hX:x ≤ X)
    (hy:2 ≤ y)(hz:2 ≤ z) :
    normalized231 b B x y z ≤ normalized231 b B X y z := by
  rcases hX.eq_or_lt with E|L
  · rw[E]
  · exact (normalized_first231 hB0 hB hx L hy hz).le

private theorem normalized_eq231 (a b B x y z : ℤ)
    (hx:0 < x)(hy:0 < y)(hz:0 < z)
    (h:a*(x*y*z)=b*((x-1)*(y-1)*(z-1))+B) :
    normalized231 b B x y z=(a:ℚ) := by
  unfold normalized231
  rw[←h]
  push_cast
  have hP:0 < (x:ℚ)*(y:ℚ)*(z:ℚ):=by
    exact mul_pos (mul_pos (by exact_mod_cast hx) (by exact_mod_cast hy)) (by exact_mod_cast hz)
  apply (div_eq_iff (ne_of_gt hP)).mpr
  ring

theorem triple_antichain231 {a b B x y z X Y Z:ℤ}
    (hB0:0 < B)(hB:B < b)(hx:2 ≤ x)(hy:2 ≤ y)(hz:2 ≤ z)
    (hX:x < X)(hY:y ≤ Y)(hZ:z ≤ Z)
    (h1:a*(x*y*z)=b*((x-1)*(y-1)*(z-1))+B)
    (h2:a*(X*Y*Z)=b*((X-1)*(Y-1)*(Z-1))+B) : False := by
  have H1:=normalized_first231 hB0 hB hx hX hy hz
  have H2:=normalized_first_le231 hB0 hB hy hY (show 2 ≤ X by omega) hz
  rw[←normalized_swap12_231 b B X y z,←normalized_swap12_231 b B X Y z] at H2
  have H3:=normalized_first_le231 hB0 hB hz hZ
      (show 2 ≤ Y by omega) (show 2 ≤ X by omega)
  rw[←normalized_swap13_231 b B X Y z,←normalized_swap13_231 b B X Y Z] at H3
  have E1:=normalized_eq231 a b B x y z (by omega) (by omega) (by omega) h1
  have E2:=normalized_eq231 a b B X Y Z (by omega) (by omega) (by omega) h2
  have H:=H1.trans_le (H2.trans H3)
  rw[E1,E2] at H
  exact (lt_irrefl _ H)

private theorem cubic_neg_location231 {a b c t:ℤ} (hab:a < b)(hbc:b < c)
    (h:(t-a)*(t-b)*(t-c) < 0) : t < a ∨ b < t ∧ t < c := by
  by_cases hA:t < a
  · exact Or.inl hA
  · right
    have htA:0 ≤ t-a:=by omega
    constructor
    · by_contra! hB
      have H:=mul_nonneg_of_nonpos_of_nonpos (show t-b ≤ 0 by omega) (show t-c ≤ 0 by omega)
      have J:=mul_nonneg htA H
      nlinarith only[h,J]
    · by_contra! hC
      have H:=mul_nonneg (mul_nonneg htA (show 0 ≤ t-b by omega)) (show 0 ≤ t-c by omega)
      linarith only[h,H]

private theorem cubic_pos_location231 {a b c t:ℤ} (hab:a < b)(hbc:b < c)
    (h:0<(t-a)*(t-b)*(t-c)) : a < t ∧ t < b ∨ c < t := by
  by_cases hC:c < t
  · exact Or.inr hC
  · left
    have htC:t-c ≤ 0:=by omega
    constructor
    · by_contra! hA
      have H:=mul_nonneg_of_nonpos_of_nonpos (show t-a ≤ 0 by omega) (show t-b ≤ 0 by omega)
      have J:=mul_nonpos_of_nonneg_of_nonpos H htC
      linarith only[h,J]
    · by_contra! hB
      have H:=mul_nonneg (show 0 ≤ t-a by omega) (show 0 ≤ t-b by omega)
      have J:=mul_nonpos_of_nonneg_of_nonpos H htC
      linarith only[h,J]

private theorem cubic_root231 {a b c t:ℤ} (h:(t-a)*(t-b)*(t-c)=0) :
    t=a ∨ t=b ∨ t=c := by
  rcases mul_eq_zero.mp h with h|h
  · rcases mul_eq_zero.mp h with h|h <;> omega
  · omega

/-- Two ordered positive integral completions of the same two
moments cannot be ordered coordinatewise. More strongly, if the
second product is larger, its least and greatest root increase
while its middle root decreases, with both middle roots between
the two extremes. This follows by comparing their monic cubics. -/
theorem triple_interlace231 (a b d g B C x y z X Y Z:ℤ)
    (hx:3 ≤ x)(hxy:x < y)(hyz:y < z)
    (hX:3 ≤ X)(hXY:X < Y)(hYZ:Y < Z)
    (ha0:0 < a)(ha:a < b)(hg0:0 < g)(hd:g < d)
    (hB0:0 < B)(hB:B < b)(hC0:0 < C)(hC:C < g)
    (hPhi:a*(x*y*z)=b*((x-1)*(y-1)*(z-1))+B)
    (hSig:g*((x+1)*(y+1)*(z+1))=d*(x*y*z)+C)
    (hPhi':a*(X*Y*Z)=b*((X-1)*(Y-1)*(Z-1))+B)
    (hSig':g*((X+1)*(Y+1)*(Z+1))=d*(X*Y*Z)+C) :
    (x*y*z < X*Y*Z → x < X ∧ Y < y ∧ z < Z) ∧
    (x*y*z=X*Y*Z → x=X ∧ y=Y ∧ z=Z) := by
  let e:=b*d+g*a-2*b*g
  let h:=b*d-g*a
  let c:=2*b*g
  let v:=b*C+g*B-c
  let L(t:ℤ):=e*t^2-h*t+c
  let f(t:ℤ):=(t-x)*(t-y)*(t-z)
  let F(t:ℤ):=(t-X)*(t-Y)*(t-Z)
  have hb:0 < b:=by omega
  have hc:0 < c:=by dsimp[c];positivity
  have hS:c*(x+y+z)=e*(x*y*z)+b*C-g*B:=by
    dsimp[c,e];linear_combination -g*hPhi+b*hSig
  have hT:c*(x*y+x*z+y*z)=h*(x*y*z)+v:=by
    dsimp[c,h,v];linear_combination g*hPhi+b*hSig
  have hS':c*(X+Y+Z)=e*(X*Y*Z)+b*C-g*B:=by
    dsimp[c,e];linear_combination -g*hPhi'+b*hSig'
  have hT':c*(X*Y+X*Z+Y*Z)=h*(X*Y*Z)+v:=by
    dsimp[c,h,v];linear_combination g*hPhi'+b*hSig'
  have hDiff(t:ℤ):c*F t-c*f t=-(X*Y*Z-x*y*z)*L t:=by
    dsimp[f,F,L]
    linear_combination -t^2*(hS'-hS)+t*(hT'-hT)
  have hOne:=triple_tail205 a b d g B C x y z hx hxy hyz ha0 ha hg0 hd
    hB0 hB hC0 hC hPhi hSig
  have hTwo:=triple_tail205 a b d g B C X Y Z hX hXY hYZ ha0 ha hg0 hd
    hB0 hB hC0 hC hPhi' hSig'
  have hLx:0 < L x:=hOne.2.2.2.2.1
  have hLy:0 < L y:=hLx.trans hOne.2.2.2.2.2.2.2.2.2.1
  have hLz:0 < L z:=hLy.trans hOne.2.2.2.2.2.2.2.2.2.2.1
  have hLX:0 < L X:=hTwo.2.2.2.2.1
  constructor
  · intro hP
    have hNeg(t:ℤ)(ht:f t=0)(hL:0 < L t):F t < 0:=by
      have E:=hDiff t
      rw[ht,mul_zero,sub_zero] at E
      have H:=mul_pos (sub_pos.mpr hP) hL
      by_contra! hn
      have J:=mul_nonneg hc.le hn
      linarith only[E,H,J]
    have hPos(t:ℤ)(ht:F t=0)(hL:0 < L t):0 < f t:=by
      have E:=hDiff t
      rw[ht,mul_zero,zero_sub] at E
      have H:=mul_pos (sub_pos.mpr hP) hL
      by_contra! hn
      have J:=mul_nonpos_of_nonneg_of_nonpos hc.le hn
      linarith only[E,H,J]
    have hXloc:=cubic_pos_location231 hxy hyz (hPos X (by simp[F]) hLX)
    have hYloc:=cubic_neg_location231 hXY hYZ (hNeg y (by simp[f]) hLy)
    have hZloc:=cubic_neg_location231 hXY hYZ (hNeg z (by simp[f]) hLz)
    have hXinner:x < X ∧ X < y:=by
      rcases hXloc with I|I
      · exact I
      · exfalso
        exact triple_antichain231 hB0 hB (by omega) (by omega) (by omega)
          (by omega:x < X) (by omega:y ≤ Y) (by omega:z ≤ Z) hPhi hPhi'
    have hYinner:Y < y ∧ y < Z:=hYloc.resolve_left (by omega)
    have hZinner:Y < z ∧ z < Z:=hZloc.resolve_left (by omega)
    exact ⟨hXinner.1,hYinner.1,hZinner.2⟩
  · intro hP
    have hEq(t:ℤ):F t=f t:=by
      have E:=hDiff t
      rw[hP,sub_self,neg_zero,zero_mul] at E
      have H:c*(F t-f t)=0:=by linear_combination E
      exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hc.ne')
    have h1:=cubic_root231 (show F x=0 by rw[hEq];simp[f])
    have h2:=cubic_root231 (show f X=0 by rw[←hEq];simp[F])
    have hXX:x=X:=by rcases h1 with I|I|I <;> rcases h2 with J|J|J <;> omega
    have h3:=cubic_root231 (show F y=0 by rw[hEq];simp[f])
    have h4:=cubic_root231 (show f Y=0 by rw[←hEq];simp[F])
    have hYY:y=Y:=by rcases h3 with I|I|I <;> rcases h4 with J|J|J <;> omega
    have h5:=cubic_root231 (show F z=0 by rw[hEq];simp[f])
    exact ⟨hXX,hYY,by rcases h5 with I|I|I <;> omega⟩

/-- The gap in products of two completions must pay the entire
normalized predecessor and successor lattice, not just differences
of the original linear equations. Any common modulus on predecessor
or successor factors can be put into these divisibilities. -/
theorem triple_product_lattice231 (a b d g B C x y z X Y Z M N:ℤ)
    (hPhi:a*(x*y*z)=b*((x-1)*(y-1)*(z-1))+B)
    (hSig:g*((x+1)*(y+1)*(z+1))=d*(x*y*z)+C)
    (hPhi':a*(X*Y*Z)=b*((X-1)*(Y-1)*(Z-1))+B)
    (hSig':g*((X+1)*(Y+1)*(Z+1))=d*(X*Y*Z)+C)
    (hM:M∣(x-1)*(y-1)*(z-1))(hM':M∣(X-1)*(Y-1)*(Z-1))
    (hN:N∣(x+1)*(y+1)*(z+1))(hN':N∣(X+1)*(Y+1)*(Z+1)) :
    b*M∣B*(X*Y*Z-x*y*z) ∧ g*N∣C*(X*Y*Z-x*y*z) := by
  obtain ⟨f,hf⟩:=hM
  obtain ⟨F,hF⟩:=hM'
  obtain ⟨u,hu⟩:=hN
  obtain ⟨U,hU⟩:=hN'
  rw[hf] at hPhi
  rw[hF] at hPhi'
  rw[hu] at hSig
  rw[hU] at hSig'
  constructor
  · refine ⟨F*(x*y*z)-f*(X*Y*Z),?_⟩
    linear_combination -(X*Y*Z)*hPhi+(x*y*z)*hPhi'
  · refine ⟨u*(X*Y*Z)-U*(x*y*z),?_⟩
    linear_combination -(X*Y*Z)*hSig+(x*y*z)*hSig'



/-- For cofactor primes 1 modulo 6 the common predecessor modulus
is 216 and the common successor modulus is 8. The nonzero lattice
gap gives effective product separation for every pair of completions. -/
theorem triple_mod6_separation231 (a b d g B C x y z X Y Z:ℤ)
    (hb:0 < b)(hg:0 < g)(hB:0 < B)(hC:0 < C)
    (hP:x*y*z < X*Y*Z)
    (hPhi:a*(x*y*z)=b*((x-1)*(y-1)*(z-1))+B)
    (hSig:g*((x+1)*(y+1)*(z+1))=d*(x*y*z)+C)
    (hPhi':a*(X*Y*Z)=b*((X-1)*(Y-1)*(Z-1))+B)
    (hSig':g*((X+1)*(Y+1)*(Z+1))=d*(X*Y*Z)+C)
    (hx:6∣x-1)(hy:6∣y-1)(hz:6∣z-1)
    (hX:6∣X-1)(hY:6∣Y-1)(hZ:6∣Z-1) :
    216*b∣B*(X*Y*Z-x*y*z) ∧ 8*g∣C*(X*Y*Z-x*y*z) ∧
    216*b ≤ B*(X*Y*Z-x*y*z) ∧ 8*g ≤ C*(X*Y*Z-x*y*z) := by
  have pred (i j k:ℤ) (hi:6∣i-1)(hj:6∣j-1)(hk:6∣k-1) :
      216∣(i-1)*(j-1)*(k-1) := by
    have H:=mul_dvd_mul (mul_dvd_mul hi hj) hk
    norm_num at H
    exact H
  have succ_two (i:ℤ)(hi:6∣i-1):2∣i+1:=by
    obtain ⟨w,hw⟩:=hi
    exact ⟨3*w+1,by omega⟩
  have succ (i j k:ℤ) (hi:6∣i-1)(hj:6∣j-1)(hk:6∣k-1) :
      8∣(i+1)*(j+1)*(k+1) := by
    have H:=mul_dvd_mul (mul_dvd_mul (succ_two i hi) (succ_two j hj)) (succ_two k hk)
    norm_num at H
    exact H
  obtain ⟨h1,h2⟩:=triple_product_lattice231 a b d g B C x y z X Y Z 216 8
    hPhi hSig hPhi' hSig' (pred x y z hx hy hz) (pred X Y Z hX hY hZ)
    (succ x y z hx hy hz) (succ X Y Z hX hY hZ)
  rw[mul_comm b 216] at h1
  rw[mul_comm g 8] at h2
  have hD:0 < X*Y*Z-x*y*z:=by omega
  have h1P:0 < B*(X*Y*Z-x*y*z):=mul_pos hB hD
  have h2P:0 < C*(X*Y*Z-x*y*z):=mul_pos hC hD
  exact ⟨h1,h2,Int.le_of_dvd h1P h1,Int.le_of_dvd h2P h2⟩

/-- Distinct prime triples can share the two moments in general.
This explicit example warns against claiming generic uniqueness. -/
theorem triple_nonunique_example231 :
    (11:ℕ).Prime ∧ (41:ℕ).Prime ∧ (43:ℕ).Prime ∧
      (13:ℕ).Prime ∧ (17:ℕ).Prime ∧ (353:ℕ).Prime ∧
      let b:ℤ:=58620
      let g:ℤ:=58620
      let B:ℤ:=38112
      let C:ℤ:=5544
      let a:ℤ:=50784
      let d:ℤ:=67032
      a*(11*41*43)=b*(10*40*42)+B ∧
      g*(12*42*44)=d*(11*41*43)+C ∧
      a*(13*17*353)=b*(12*16*352)+B ∧
      g*(14*18*354)=d*(13*17*353)+C := by
  norm_num


/-- In the actual congruence class 1 modulo 6, increasing the
product shrinks the gap between the two least primes by at least 12
and increases the largest prime by at least 6. In particular a
candidate whose first gap is 6 or 12 cannot have a successor in
product order with the same prefix. -/
theorem interlace_mod6_gap231 (x y z X Y Z:ℤ)
    (h1:x < X)(h2:X < Y)(h3:Y < y)(h4:z < Z)
    (hx:6∣x-1)(hy:6∣y-1)(hz:6∣z-1)
    (hX:6∣X-1)(hY:6∣Y-1)(hZ:6∣Z-1) :
    12+(Y-X) ≤ y-x ∧ 6+z ≤ Z ∧ 18 ≤ y-x := by
  obtain ⟨i,hi⟩:=hx
  obtain ⟨j,hj⟩:=hy
  obtain ⟨k,hk⟩:=hz
  obtain ⟨I,hI⟩:=hX
  obtain ⟨J,hJ⟩:=hY
  obtain ⟨K,hK⟩:=hZ
  omega

/-- A fixed prefix carries the comparison constraint for every
other candidate triple. -/
private def TripleSearch231 (S:Finset ℕ)(A β B D γ C:ℕ):Prop :=
  ∀ (V:Finset ℕ)(x y z:ℕ),V⊆S → 3 ≤ x → x < y → y < z →
    S\V={x,y,z} →
    let a:ℤ:=(A*pProd174 V:ℕ)
    let b:ℤ:=(β*pMinus174 V:ℕ)
    let d:ℤ:=(D*pProd174 V:ℕ)
    let g:ℤ:=(γ*pPlus174 V:ℕ)
    let P:ℤ:=(x:ℤ)*y*z
    ∀ X Y Z:ℤ,3 ≤ X → X < Y → Y < Z →
      a*(X*Y*Z)=b*((X-1)*(Y-1)*(Z-1))+B →
      g*((X+1)*(Y+1)*(Z+1))=d*(X*Y*Z)+C →
      ((P < X*Y*Z → (x:ℤ) < X ∧ Y < (y:ℤ) ∧ (z:ℤ) < Z) ∧
        (P=X*Y*Z → (x:ℤ)=X ∧ (y:ℤ)=Y ∧ (z:ℤ)=Z) ∧
        (X*Y*Z < P → X < (x:ℤ) ∧ (y:ℤ) < Y ∧ Z < (z:ℤ))) ∧
      ∀ M N:ℤ,M∣((x:ℤ)-1)*((y:ℤ)-1)*((z:ℤ)-1) →
        M∣(X-1)*(Y-1)*(Z-1) →
        N∣((x:ℤ)+1)*((y:ℤ)+1)*((z:ℤ)+1) →
        N∣(X+1)*(Y+1)*(Z+1) →
        b*M∣(B:ℤ)*(X*Y*Z-P) ∧ g*N∣(C:ℤ)*(X*Y*Z-P)

private theorem triple_search_rules231 (S : Finset ℕ) (A β B D γ C : ℕ)
    (h : ∀ t∈S,2 ≤ t) (hA : 0 < A) (hB0 : 0 < B) (hBβ : B < β)
    (hC0 : 0 < C) (hC : C < γ)
    (hPhi : A*pProd174 S=β*pMinus174 S+B)
    (hSig : γ*pPlus174 S=D*pProd174 S+C) :
    TripleSearch231 S A β B D γ C := by
  intro V x y z hV hx hxy hyz hTriple
  let W := S\V
  have hUnion : V∪W=S := Finset.union_sdiff_of_subset hV
  have hDis : Disjoint V W := Finset.disjoint_sdiff
  have hxW : x∈W := by change x∈S\V;rw [hTriple];simp
  have hW : W.Nonempty := ⟨x,hxW⟩
  have hV2 : ∀ t∈V,2 ≤ t := fun t ht=>h t (hV ht)
  have hW2 : ∀ t∈W,2 ≤ t := fun t ht=>h t ((Finset.mem_sdiff.mp ht).1)
  obtain ⟨hP,hF,hG,_,_⟩ := prod_pos174 V hV2
  have hProd : pProd174 S=pProd174 V*pProd174 W := by
    calc
      _=pProd174 (V∪W):=congrArg pProd174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hMinus : pMinus174 S=pMinus174 V*pMinus174 W := by
    calc
      _=pMinus174 (V∪W):=congrArg pMinus174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hPlus : pPlus174 S=pPlus174 V*pPlus174 W := by
    calc
      _=pPlus174 (V∪W):=congrArg pPlus174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hPhi' : A*pProd174 V*pProd174 W=β*pMinus174 V*pMinus174 W+B := by
    rw [hProd,hMinus] at hPhi
    nlinarith only [hPhi]
  have hSig' : γ*pPlus174 V*pPlus174 W=D*pProd174 V*pProd174 W+C := by
    rw [hProd,hPlus] at hSig
    nlinarith only [hSig]
  have ha := prefix_phi174 W A β B _ _ hW2 hW hF hBβ hPhi'
  have hd := prefix_sigma174 W D γ C _ _ hW2 hW hG hC hSig'
  have hB' : B < β*pMinus174 V := hBβ.trans_le (by simpa using Nat.mul_le_mul_left β hF)
  have hC' : C < γ*pPlus174 V := hC.trans_le (by simpa using Nat.mul_le_mul_left γ hG)
  have hxny : x≠y := hxy.ne
  have hxnz : x≠z := (hxy.trans hyz).ne
  have hynz : y≠z := hyz.ne
  have hxnot : x∉({y,z}:Finset ℕ) := by simp [hxny,hxnz]
  have hynot : y∉({z}:Finset ℕ) := by simpa using hynz
  change W={x,y,z} at hTriple
  rw [hTriple] at hPhi' hSig'
  simp only [pProd174,pMinus174,pPlus174,Finset.prod_insert hxnot,
    Finset.prod_insert hynot,Finset.prod_singleton] at hPhi' hSig'
  have hXP : 1 ≤ x := by omega
  have hYP : 1 ≤ y := by omega
  have hZP : 1 ≤ z := by omega
  have hPhiN : A*pProd174 V*(x*y*z)=β*pMinus174 V*((x-1)*(y-1)*(z-1))+B := by
    simpa only [pProd174,pMinus174,mul_assoc] using hPhi'
  have hSigN : γ*pPlus174 V*((x+1)*(y+1)*(z+1))=D*pProd174 V*(x*y*z)+C := by
    simpa only [pProd174,pPlus174,mul_assoc] using hSig'
  zify [hXP,hYP,hZP] at hPhiN hSigN

  have ha0I : (0:ℤ) < ((A*pProd174 V:ℕ):ℤ) := by
    exact_mod_cast Nat.mul_pos hA hP
  have haI : ((A*pProd174 V:ℕ):ℤ) < ((β*pMinus174 V:ℕ):ℤ) := by exact_mod_cast ha
  have hg0I : (0:ℤ) < ((γ*pPlus174 V:ℕ):ℤ) := by
    exact_mod_cast Nat.mul_pos (by omega:0<γ) hG
  have hdI : ((γ*pPlus174 V:ℕ):ℤ) < ((D*pProd174 V:ℕ):ℤ) := by exact_mod_cast hd
  have hBI : ((B:ℕ):ℤ) < ((β*pMinus174 V:ℕ):ℤ) := by exact_mod_cast hB'
  have hCI : ((C:ℕ):ℤ) < ((γ*pPlus174 V:ℕ):ℤ) := by exact_mod_cast hC'
  have hPhiI : ((A*pProd174 V:ℕ):ℤ)*((x:ℤ)*y*z)=
      ((β*pMinus174 V:ℕ):ℤ)*(((x:ℤ)-1)*((y:ℤ)-1)*((z:ℤ)-1))+B := by
    push_cast
    exact hPhiN
  have hSigI : ((γ*pPlus174 V:ℕ):ℤ)*(((x:ℤ)+1)*((y:ℤ)+1)*((z:ℤ)+1))=
      ((D*pProd174 V:ℕ):ℤ)*((x:ℤ)*y*z)+C := by
    push_cast
    exact hSigN
  dsimp only
  intro X Y Z hX hXY hYZ hPh hSi
  have hForward := triple_interlace231 _ _ _ _ _ _ _ _ _ X Y Z
    (by exact_mod_cast hx) (by exact_mod_cast hxy) (by exact_mod_cast hyz)
    hX hXY hYZ ha0I haI hg0I hdI (by exact_mod_cast hB0) hBI
    (by exact_mod_cast hC0) hCI hPhiI hSigI hPh hSi
  have hBackward := triple_interlace231 _ _ _ _ _ _ X Y Z _ _ _
    hX hXY hYZ (by exact_mod_cast hx) (by exact_mod_cast hxy) (by exact_mod_cast hyz)
    ha0I haI hg0I hdI (by exact_mod_cast hB0) hBI
    (by exact_mod_cast hC0) hCI hPh hSi hPhiI hSigI
  refine ⟨⟨hForward.1,hForward.2,hBackward.1⟩,?_⟩
  intro M N hM hM' hN hN'
  exact triple_product_lattice231 _ _ _ _ _ _ _ _ _ _ _ _ M N
    hPhiI hSigI hPh hSi hM hM' hN hN'

/-- For an exact signed moment aP=bF+B, the reduced product residue
is computed by a single extended-gcd operation. No coprimality
assumption on the original coefficients is needed. -/
private def productResidue234 (a b:ℕ)(B:ℤ):ℕ :=
  ((Nat.gcdA a b*B)%(b:ℤ)).toNat/(a.gcd b)

theorem signed_moment_residue234 (a b P:ℕ)(F B:ℤ)(hb:0 < b)
    (hEq:(a:ℤ)*P=(b:ℤ)*F+B):
    P%(b/(a.gcd b))=productResidue234 a b B := by
  let k:=a.gcd b
  let v:=b/k
  have hk:0 < k:=Nat.gcd_pos_of_pos_right a hb
  have hkD:k∣b:=Nat.gcd_dvd_right a b
  have hkv:k*v=b:=Nat.mul_div_cancel' hkD
  have hG:((k:ℕ):ℤ)=(a:ℤ)*Nat.gcdA a b+(b:ℤ)*Nat.gcdB a b:=Nat.gcd_eq_gcd_ab a b
  have hI:((k:ℕ):ℤ)*P=(b:ℤ)*(Nat.gcdA a b*F+Nat.gcdB a b*P)+Nat.gcdA a b*B:=by
    linear_combination (P:ℤ)*hG+Nat.gcdA a b*hEq
  have hI':((k:ℕ):ℤ)*P%(b:ℤ)=(Nat.gcdA a b*B)%(b:ℤ):=by
    rw[hI,Int.mul_add_emod_self_left]
  have hN:=congrArg Int.toNat hI'
  rw[←Int.natCast_mul,←Int.natCast_mod,Int.toNat_natCast] at hN
  have hJ:(k*P)%b=k*(P%v):=by
    calc
      _=(k*P)%(k*v):=congrArg (fun t:ℕ=>(k*P)%t) hkv.symm
      _=_:=Nat.mul_mod_mul_left k P v
  rw[hJ] at hN
  have hR:=congrArg (fun t:ℕ=>t/k) hN
  change k*(P%v)/k=((Nat.gcdA a b*B)%(b:ℤ)).toNat/k at hR
  rw[Nat.mul_div_cancel_left _ hk] at hR
  exact hR

/-- Two moment equations constrain every candidate product to a
single residue modulo the lcm of the reduced coefficient moduli. -/
private def jointMod234 (a b d g:ℕ):ℕ :=
  (b/(a.gcd b)).lcm (g/(d.gcd g))

theorem joint_product_residue234 (a b d g P Q:ℕ)(B C:ℤ)
    (F G F' G':ℤ)(hb:0 < b)(hg:0 < g)
    (hPhi:(a:ℤ)*P=(b:ℤ)*F+B)(hSig:(d:ℤ)*P=(g:ℤ)*G-C)
    (hPhi':(a:ℤ)*Q=(b:ℤ)*F'+B)(hSig':(d:ℤ)*Q=(g:ℤ)*G'-C):
    P≡Q [MOD jointMod234 a b d g] := by
  let v:=b/(a.gcd b)
  let w:=g/(d.gcd g)
  have hV:P≡Q [MOD v]:=
    (signed_moment_residue234 a b P F B hb hPhi).trans
      (signed_moment_residue234 a b Q F' B hb hPhi').symm
  have hS:(d:ℤ)*P=(g:ℤ)*G+(-C):=by linarith
  have hS':(d:ℤ)*Q=(g:ℤ)*G'+(-C):=by linarith
  have hW:P≡Q [MOD w]:=
    (signed_moment_residue234 d g P G (-C) hg hS).trans
      (signed_moment_residue234 d g Q G' (-C) hg hS').symm
  change P≡Q [MOD v.lcm w]
  by_cases hPQ:P≤Q
  · exact (Nat.modEq_iff_dvd' hPQ).mpr (Nat.lcm_dvd
      ((Nat.modEq_iff_dvd' hPQ).mp hV) ((Nat.modEq_iff_dvd' hPQ).mp hW))
  · have hQP:Q≤P:=by omega
    exact ((Nat.modEq_iff_dvd' hQP).mpr (Nat.lcm_dvd
      ((Nat.modEq_iff_dvd' hQP).mp hV.symm) ((Nat.modEq_iff_dvd' hQP).mp hW.symm))).symm

/-- If the moment residual multiplied by the product is smaller
than the original modulus, the residue has no wrap. -/
private theorem residue_exact234 (a b P B:ℕ)(hD:a.gcd b∣B)
    (hB:0 < B)(hSmall:B*P < b)(Z:ℤ)
    (hMod:P%(b/(a.gcd b))=productResidue234 a b Z):
    P < b/(a.gcd b) ∧ P=productResidue234 a b Z := by
  let k:=a.gcd b
  have hb:0<b:=by omega
  have hk:0<k:=Nat.gcd_pos_of_pos_right a hb
  have hkB:k≤B:=Nat.le_of_dvd hB hD
  have hK:k*P<b:=(Nat.mul_le_mul_right P hkB).trans_lt hSmall
  have hkv:k*(b/k)=b:=Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hP:P < b/k:=Nat.lt_of_mul_lt_mul_left (hK.trans_eq hkv.symm)
  exact ⟨hP,by rw[Nat.mod_eq_of_lt hP] at hMod;exact hMod⟩

/-- Meet-in-the-middle certificate, for every selected prefix.
The complement product has two computable residues and one joint
period. If its product does not exceed the known prefix product,
both residues separately recover it exactly. More generally the
explicit scaled bounds B*P<b and C*P<g are independent certificates. -/
private def ComplementRecovery234 (S:Finset ℕ)(A β B D γ C:ℕ):Prop :=
  ∀ V:Finset ℕ,V⊆S →
    let W:=S\V
    let P:=pProd174 W
    let a:=A*pProd174 V
    let b:=β*pMinus174 V
    let d:=D*pProd174 V
    let g:=γ*pPlus174 V
    let v:=b/(a.gcd b)
    let w:=g/(d.gcd g)
    a.gcd b∣B ∧ d.gcd g∣C ∧
    P%v=productResidue234 a b B ∧ P%w=productResidue234 d g (-(C:ℤ)) ∧
    (B*P < b → P<v ∧ P=productResidue234 a b B) ∧
    (C*P < g → P<w ∧ P=productResidue234 d g (-(C:ℤ))) ∧
    (P≤pProd174 V → P<v ∧ P<w ∧
      P=productResidue234 a b B ∧ P=productResidue234 d g (-(C:ℤ))) ∧
    ∀ Q:ℕ,∀ F G:ℤ,
      (a:ℤ)*Q=(b:ℤ)*F+B → (d:ℤ)*Q=(g:ℤ)*G-C →
      P≡Q [MOD jointMod234 a b d g] ∧
      (P<jointMod234 a b d g → Q<jointMod234 a b d g → P=Q)

private theorem complement_recovery234 (S:Finset ℕ)(A β B D γ C:ℕ)
    (h:∀ t∈S,2≤t)(hB:0 < B)(hC:0 < C)(hβ:2*B < β)(hγ:C < γ)
    (hHalf:pProd174 S≤2*pMinus174 S)
    (hPhi:A*pProd174 S=β*pMinus174 S+B)
    (hSig:γ*pPlus174 S=D*pProd174 S+C):
    ComplementRecovery234 S A β B D γ C := by
  intro V hV
  let W:=S\V
  let P:=pProd174 W
  let a:=A*pProd174 V
  let b:=β*pMinus174 V
  let d:=D*pProd174 V
  let g:=γ*pPlus174 V
  let v:=b/(a.gcd b)
  let w:=g/(d.gcd g)
  have hUnion:V∪W=S:=Finset.union_sdiff_of_subset hV
  have hDis:Disjoint V W:=Finset.disjoint_sdiff
  obtain ⟨hPV,hFV,hGV,hFP,hPG⟩:=prod_pos174 V (fun t ht=>h t (hV ht))
  obtain ⟨hPW,hFW,hGW,hFWP,hPWG⟩:=prod_pos174 W (fun t ht=>h t ((Finset.mem_sdiff.mp ht).1))
  have hProd:pProd174 S=pProd174 V*P:=by
    calc
      _=pProd174 (V∪W):=congrArg pProd174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hMinus:pMinus174 S=pMinus174 V*pMinus174 W:=by
    calc
      _=pMinus174 (V∪W):=congrArg pMinus174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hPlus:pPlus174 S=pPlus174 V*pPlus174 W:=by
    calc
      _=pPlus174 (V∪W):=congrArg pPlus174 hUnion.symm
      _=_:=Finset.prod_union hDis
  have hPhiW:a*P=b*pMinus174 W+B:=by
    rw[hProd,hMinus] at hPhi
    dsimp[a,b]
    nlinarith only[hPhi]
  have hSigW:g*pPlus174 W=d*P+C:=by
    rw[hProd,hPlus] at hSig
    dsimp[d,g]
    nlinarith only[hSig]
  have hb:0 < b:=Nat.mul_pos (by omega) hFV
  have hg:0 < g:=Nat.mul_pos (by omega) hGV
  have hDB:a.gcd b∣B:=by
    have I:=dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) P
    have J:=dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) (pMinus174 W)
    have K:=Nat.dvd_sub I J
    rwa[hPhiW,Nat.add_sub_cancel_left] at K
  have hDC:d.gcd g∣C:=by
    have I:=dvd_mul_of_dvd_left (Nat.gcd_dvd_right d g) (pPlus174 W)
    have J:=dvd_mul_of_dvd_left (Nat.gcd_dvd_left d g) P
    have K:=Nat.dvd_sub I J
    rwa[hSigW,Nat.add_sub_cancel_left] at K
  have hPhiI:(a:ℤ)*P=(b:ℤ)*pMinus174 W+B:=by exact_mod_cast hPhiW
  have hSigI':(g:ℤ)*pPlus174 W=(d:ℤ)*P+C:=by exact_mod_cast hSigW
  have hSigI:(d:ℤ)*P=(g:ℤ)*pPlus174 W+(-(C:ℤ)):=by linarith
  have E:=signed_moment_residue234 a b P (pMinus174 W) B hb hPhiI
  have J:=signed_moment_residue234 d g P (pPlus174 W) (-(C:ℤ)) hg hSigI
  have hHalfV:pProd174 V≤2*pMinus174 V:=by
    rw[hProd,hMinus] at hHalf
    have K:=Nat.mul_le_mul_left (2*pMinus174 V) hFWP
    have I:pProd174 V*P≤(2*pMinus174 V)*P:=by dsimp[P] at *;nlinarith only[hHalf,K]
    exact Nat.le_of_mul_le_mul_right I hPW
  have hRecoverB (hSmall:B*P < b):P<v ∧ P=productResidue234 a b B:=
    residue_exact234 a b P B hDB hB hSmall B E
  have hRecoverC (hSmall:C*P < g):P<w ∧ P=productResidue234 d g (-(C:ℤ)):=
    residue_exact234 d g P C hDC hC hSmall (-(C:ℤ)) J
  change a.gcd b∣B ∧ d.gcd g∣C ∧ P%v=productResidue234 a b B ∧
    P%w=productResidue234 d g (-(C:ℤ)) ∧ _ 
  refine ⟨hDB,hDC,E,J,hRecoverB,hRecoverC,?_,?_⟩
  · intro hOrder
    have I:=Nat.mul_le_mul_left B (hOrder.trans hHalfV)
    have K:=Nat.mul_lt_mul_of_pos_right hβ hFV
    have hSmall:B*P < b:=by dsimp[b];nlinarith only[I,K]
    have I':=Nat.mul_le_mul_left C (hOrder.trans hPG)
    have K':=Nat.mul_lt_mul_of_pos_right hγ hGV
    have hSmall':C*P < g:=by dsimp[g];nlinarith only[I',K']
    obtain ⟨Lv,Rv⟩:=hRecoverB hSmall
    obtain ⟨Lw,Rw⟩:=hRecoverC hSmall'
    exact ⟨Lv,Lw,Rv,Rw⟩
  · intro Q F G hPhiQ hSigQ
    have L:=joint_product_residue234 a b d g P Q B C (pMinus174 W) (pPlus174 W) F G
      hb hg hPhiI (by linarith) hPhiQ hSigQ
    exact ⟨L,fun hP hQ=>L.eq_of_lt_of_lt hP hQ⟩


/-- The two reduced residues can be combined explicitly using one more
extended-gcd computation, even when their moduli are not coprime. -/
private def combineResidues235 (v w x y : ℕ) : ℕ :=
  x + v * productResidue234 v w ((y : ℤ) - x)

theorem combined_residue235 (v w P : ℕ) (hv : 0 < v) (hw : 0 < w) :
    P % (v.lcm w) = combineResidues235 v w (P % v) (P % w) := by
  let k := P/v
  let t := P/w
  let x := P%v
  let y := P%w
  let e := v.gcd w
  let W := w/e
  have hx : x < v := Nat.mod_lt _ hv
  have hX : P=x+v*k := (Nat.mod_add_div P v).symm
  have hY : P=y+w*t := (Nat.mod_add_div P w).symm
  have hXI : (P:ℤ)=(x:ℤ)+(v:ℤ)*k := by exact_mod_cast hX
  have hYI : (P:ℤ)=(y:ℤ)+(w:ℤ)*t := by exact_mod_cast hY
  have hEq : (v:ℤ)*k=(w:ℤ)*t+((y:ℤ)-x) := by linarith
  have hK := signed_moment_residue234 v w k t ((y:ℤ)-x) hw hEq
  change k%W=productResidue234 v w ((y:ℤ)-x) at hK
  have hW : 0 < W := Nat.div_gcd_pos_of_pos_right v hw
  have hL : v.lcm w=v*W := by
    rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right v w)]
  have heq : P=x+v*(k%W)+(v*W)*(k/W) := by
    have H := Nat.mod_add_div k W
    calc
      P=x+v*k := hX
      _=x+v*(k%W+W*(k/W)) := congrArg (fun z=>x+v*z) H.symm
      _=_ := by ring
  have hlt : x+v*(k%W) < v*W := by
    have hh : k%W < W := Nat.mod_lt _ hW
    have I := Nat.mul_le_mul_left v (show k%W+1≤W by omega)
    rw [Nat.mul_add, Nat.mul_one] at I
    omega
  change P%(v.lcm w)=x+v*productResidue234 v w ((y:ℤ)-x)
  rw [hL, ←hK]
  conv_lhs => rw [heq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Joint modulus loss has an exact cross-content bound. Instead of
separately losing B, C and a common coefficient divisor, lose only
gcd(U,C) times the fixed cross residual. The proof cancels the entire
known product from the predecessor modulus. -/
private theorem joint_content235 (A D U b g B C P F G : ℕ)
    (hb : 0 < b) (hg : 0 < g) (hc : 0 < C) (hU : U.Coprime b)
    (hPhi : (A*U)*P=b*F+B) (hSig : g*G=(D*U)*P+C) :
    let a:=A*U
    let d:=D*U
    let h:=a.gcd b
    let k:=d.gcd g
    let v:=b/h
    let w:=g/k
    let K:=h*k*(v.gcd w)
    let L:=v.lcm w
    K*L=b*g ∧ K∣(U.gcd C)*(D*B+A*C) ∧
      b*g∣(U.gcd C)*(D*B+A*C)*L := by
  dsimp only
  let a:=A*U
  let d:=D*U
  let h:=a.gcd b
  let k:=d.gcd g
  let v:=b/h
  let w:=g/k
  let e:=v.gcd w
  let K:=h*k*e
  let L:=v.lcm w
  have hh : h∣b := Nat.gcd_dvd_right a b
  have hk : k∣g := Nat.gcd_dvd_right d g
  have hv : h*v=b := Nat.mul_div_cancel' hh
  have hw : k*w=g := Nat.mul_div_cancel' hk
  have hA : h∣a := Nat.gcd_dvd_left a b
  have hD : k∣d := Nat.gcd_dvd_left d g
  have heV : e∣v := Nat.gcd_dvd_left v w
  have heW : e∣w := Nat.gcd_dvd_right v w
  have hEL : e*L=v*w := Nat.gcd_mul_lcm v w
  have hKL : K*L=b*g := by
    calc
      _=(h*k)*(e*L) := by dsimp[K];ring
      _=(h*v)*(k*w) := by rw[hEL];ring
      _=_ := by rw[hv,hw]
  have hhe : h*e∣b := by
    rw [←hv]
    exact mul_dvd_mul_left _ heV
  have hke : k*e∣g := by
    rw [←hw]
    exact mul_dvd_mul_left _ heW
  have hKG : K∣a*g*G := by
    have J := mul_dvd_mul hA hke
    exact dvd_mul_of_dvd_left (by simpa only[K,mul_assoc] using J) G
  have hKF : K∣d*b*F := by
    have J := mul_dvd_mul hD hhe
    exact dvd_mul_of_dvd_left (by simpa only[K,mul_assoc,mul_left_comm,mul_comm] using J) F
  have hCross : a*g*G=d*b*F+U*(D*B+A*C) := by
    change a*P=b*F+B at hPhi
    change g*G=d*P+C at hSig
    calc
      a*g*G=a*(g*G) := by ring
      _=a*(d*P+C) := by rw[hSig]
      _=d*(a*P)+a*C := by ring
      _=d*(b*F+B)+a*C := by rw[hPhi]
      _=d*b*F+U*(D*B+A*C) := by dsimp[a,d];ring
  have hK0 : K∣U*(D*B+A*C) := by
    have J:=Nat.dvd_sub hKG hKF
    rwa[hCross,Nat.add_sub_cancel_left] at J
  have hKC : k∣C := by
    have I := dvd_mul_of_dvd_left hk G
    have J := dvd_mul_of_dvd_left hD P
    have E := Nat.dvd_sub I J
    change g*G=d*P+C at hSig
    rwa[hSig,Nat.add_sub_cancel_left] at E
  have hUH : U.Coprime (h*e) := hU.of_dvd_right hhe
  have hGK : U.gcd K=U.gcd k := by
    have eq : K=(h*e)*k := by dsimp[K];ring
    rw [eq, Nat.gcd_mul_right_right_of_gcd_eq_one hUH.gcd_eq_one]
  have hGCD : K.gcd U∣U.gcd C := by
    rw [Nat.gcd_comm K U,hGK]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hKC)
  have hK1 : K∣(K.gcd U)*(D*B+A*C) :=
    Nat.dvd_gcd_mul_iff_dvd_mul.mpr hK0
  have hK2 : K∣(U.gcd C)*(D*B+A*C) :=
    hK1.trans (mul_dvd_mul_right hGCD _)
  refine ⟨hKL,hK2,?_⟩
  rw [←hKL]
  exact mul_dvd_mul_right hK2 _

/-- At most four primes larger than r can divide the sigma carrier,
which is less than r^5. A carrier-free selected prefix incurs no
extra loss from its own prime factors. -/
private theorem exceptional_prefix235 (S : Finset ℕ) (r C : ℕ)
    (hr : 2 ≤ r) (hC : 0 < C) (hCap : C < r^5)
    (h : ∀ t∈S,t.Prime ∧ r < t) :
    (S.filter fun t=>t∣C).card≤4 := by
  let X:=S.filter fun t=>t∣C
  have hsub : X⊆C.primeFactors := by
    intro t ht
    obtain ⟨htS,htC⟩:=Finset.mem_filter.mp ht
    exact Nat.mem_primeFactors.mpr ⟨(h t htS).1,htC,by omega⟩
  have hProd : pProd174 X∣C :=
    (Finset.prod_dvd_prod_of_subset X C.primeFactors (fun t:ℕ=>t) hsub).trans (Nat.prod_primeFactors_dvd C)
  have hPow : r^X.card≤pProd174 X := by
    calc
      _=∏ _t∈X,r := by simp
      _≤pProd174 X := by
        unfold pProd174
        exact Finset.prod_le_prod' (s:=X) (fun t ht=>(h t (Finset.mem_filter.mp ht).1).2.le)
  change X.card≤4
  by_contra! hbad
  have h1 : r^5≤r^X.card := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := Nat.le_of_dvd hC hProd
  omega

/-- If every selected prime is at least T and every omitted prime is
at most T, three extra exponent slots cover the sigma-carrier loss.
This implements the one-third-plus-one enumeration strategy. -/
private theorem cubic_card235 (V W:Finset ℕ)(r T:ℕ)
    (hr:4096≤r)(hT:r < T)(hV:∀ t∈V,T≤t)(hW:∀ t∈W,t≤T)
    (hcard:W.card+3≤2*V.card)(hP:0 < pProd174 W):
    24*r^2*pProd174 W < (pProd174 V)^2 := by
  let U:=pProd174 V
  let P:=pProd174 W
  have hUp:T^V.card≤U:=by
    calc
      _=∏ _t∈V,T:=by simp
      _≤U:=by dsimp[U,pProd174];exact Finset.prod_le_prod' hV
  have hPp:P≤T^W.card:=by
    calc
      _≤∏ _t∈W,T:=by dsimp[P,pProd174];exact Finset.prod_le_prod' hW
      _=_:=by simp
  have hT3:24*r^2 < T^3 := by
    have I:24*r^2 < r^3:=by
      have J:=Nat.mul_lt_mul_of_pos_right (show 24 < r by omega) (show 0 < r^2 by positivity)
      nlinarith only[J]
    exact I.trans_le (Nat.pow_le_pow_left hT.le _)
  have hpow:T^(W.card+3)≤T^(2*V.card):=Nat.pow_le_pow_right (by omega) hcard
  have hUp2:T^(2*V.card)≤U^2:=by
    rw [mul_comm 2 V.card,pow_mul]
    exact Nat.pow_le_pow_left hUp _
  calc
    _ < T^3*P:=Nat.mul_lt_mul_of_pos_right hT3 hP
    _≤T^3*T^W.card:=Nat.mul_le_mul_left _ hPp
    _=T^(W.card+3):=by rw[pow_add,mul_comm]
    _≤_:=hpow.trans hUp2

private theorem cubic_card_free235 (V W:Finset ℕ)(T:ℕ)
    (hT:0 < T)(hV:∀ t∈V,T≤t)(hW:∀ t∈W,t≤T)
    (hcard:W.card≤2*V.card):pProd174 W≤(pProd174 V)^2 := by
  have hUp:T^V.card≤pProd174 V:=by
    calc
      _=∏ _t∈V,T:=by simp
      _≤pProd174 V:=by unfold pProd174;exact Finset.prod_le_prod' hV
  have hPp:pProd174 W≤T^W.card:=by
    calc
      _≤∏ _t∈W,T:=by unfold pProd174;exact Finset.prod_le_prod' hW
      _=_:=by simp
  have H:T^(2*V.card)≤(pProd174 V)^2:=by
    rw [mul_comm 2 V.card,pow_mul]
    exact Nat.pow_le_pow_left hUp _
  exact hPp.trans ((Nat.pow_le_pow_right hT hcard).trans H)

/-- Global cubic meet-in-the-middle certificate. The exact combined
residue is sufficient even with noncoprime moduli. D*B+A*C is fixed
throughout all prefix choices. -/
private def CubicRecovery235 (S:Finset ℕ)(r A β B D γ C:ℕ):Prop :=
  (S.filter fun t=>t∣C).card≤4 ∧
  ∀ V:Finset ℕ,V⊆S →
    let U:=pProd174 V
    let P:=pProd174 (S\V)
    let a:=A*U
    let b:=β*pMinus174 V
    let d:=D*U
    let g:=γ*pPlus174 V
    let h:=a.gcd b
    let k:=d.gcd g
    let v:=b/h
    let w:=g/k
    let L:=v.lcm w
    let E:=D*B+A*C
    let z:=combineResidues235 v w (productResidue234 a b B) (productResidue234 d g (-(C:ℤ)))
    U.Coprime b ∧ b*g∣(U.gcd C)*E*L ∧
    r^2*U^2≤12*(U.gcd C)*L ∧ P%L=z ∧
    (12*(U.gcd C)*P < r^2*U^2 → P < L ∧ P=z) ∧
    ((∀ t∈V, ¬t∣C) → P≤U^2 → P < L ∧ P=z) ∧
    (24*r^2*P < U^2 → P < L ∧ P=z) ∧
    ∀ T:ℕ,r < T → (∀ t∈V,T≤t) → (∀ t∈S\V,t≤T) →
      ((S\V).card+3≤2*V.card → P < L ∧ P=z) ∧
      ((∀ t∈V,¬t∣C) → (S\V).card≤2*V.card → P < L ∧ P=z)

private theorem cubic_recovery235 (S:Finset ℕ)(r A β B D γ C:ℕ)
    (hr:4096≤r)(h:∀ t∈S,t.Prime ∧ r < t)
    (hB:0 < B)(hBr:B < r)(hC:0 < C)(hCcap:C < 2*r^4)
    (hβ:r^3≤β)(hγ:r^6≤γ)(hA:A≤2*β)(hD:D≤2*γ)
    (hHalf:pProd174 S≤2*pMinus174 S)
    (hPhi:A*pProd174 S=β*pMinus174 S+B)
    (hSig:γ*pPlus174 S=D*pProd174 S+C):
    CubicRecovery235 S r A β B D γ C := by
  have hR5 : C < r^5 := by
    have J:=Nat.mul_lt_mul_of_pos_right (show 2 < r by omega) (show 0 < r^4 by positivity)
    rw [←pow_succ'] at J
    exact hCcap.trans J
  refine ⟨exceptional_prefix235 S r C (by omega) hC hR5 h,?_⟩
  intro V hV
  let W:=S\V
  let U:=pProd174 V
  let P:=pProd174 W
  let a:=A*U
  let b:=β*pMinus174 V
  let d:=D*U
  let g:=γ*pPlus174 V
  let hh:=a.gcd b
  let kk:=d.gcd g
  let v:=b/hh
  let w:=g/kk
  let L:=v.lcm w
  let E:=D*B+A*C
  let z:=combineResidues235 v w (productResidue234 a b B) (productResidue234 d g (-(C:ℤ)))
  have hUnion:V∪W=S:=Finset.union_sdiff_of_subset hV
  have hDis:Disjoint V W:=Finset.disjoint_sdiff
  obtain ⟨hU,hFV,hGV,hFP,hPG⟩:=prod_pos174 V (fun t ht=>(h t (hV ht)).1.two_le)
  obtain ⟨hPW,hFW,hGW,hFWP,hPWG⟩:=prod_pos174 W (fun t ht=>(h t (Finset.mem_sdiff.mp ht).1).1.two_le)
  have hProd:pProd174 S=U*P:=by rw[←hUnion];exact Finset.prod_union hDis
  have hMinus:pMinus174 S=pMinus174 V*pMinus174 W:=by rw[←hUnion];exact Finset.prod_union hDis
  have hPlus:pPlus174 S=pPlus174 V*pPlus174 W:=by rw[←hUnion];exact Finset.prod_union hDis
  have hPhiW:a*P=b*pMinus174 W+B:=by
    rw[hProd,hMinus] at hPhi
    dsimp[a,b]
    nlinarith only[hPhi]
  have hSigW:g*pPlus174 W=d*P+C:=by
    rw[hProd,hPlus] at hSig
    dsimp[d,g]
    nlinarith only[hSig]
  have hβ0:0 < β:=lt_of_lt_of_le (by positivity) hβ
  have hγ0:0 < γ:=lt_of_lt_of_le (by positivity) hγ
  have hb:0 < b:=Nat.mul_pos hβ0 hFV
  have hg:0 < g:=Nat.mul_pos hγ0 hGV
  have hUb : U.Coprime b := by
    apply Nat.coprime_prod_left_iff.mpr
    intro t ht
    have htp: t.Prime := (h t (hV ht)).1
    apply htp.coprime_iff_not_dvd.mpr
    intro htb
    have htU : t∣U := Finset.dvd_prod_of_mem (fun t:ℕ=>t) ht
    have hta : t∣a := dvd_mul_of_dvd_right htU A
    have J := Nat.dvd_sub (dvd_mul_of_dvd_left hta P) (dvd_mul_of_dvd_left htb (pMinus174 W))
    rw[hPhiW,Nat.add_sub_cancel_left] at J
    have K:=Nat.le_of_dvd hB J
    have H: r < t := (h t (hV ht)).2
    omega
  have hHalfV:U≤2*pMinus174 V:=by
    rw[hProd,hMinus] at hHalf
    have K:=Nat.mul_le_mul_left (2*pMinus174 V) hFWP
    have I:U*P≤(2*pMinus174 V)*P:=by dsimp[P] at *;nlinarith only[hHalf,K]
    exact Nat.le_of_mul_le_mul_right I hPW
  have hEH : r^2*E≤6*(β*γ) := by
    have rb : r^2*B≤β := by
      exact (Nat.mul_le_mul_left (r^2) hBr.le).trans (by simpa[pow_succ] using hβ)
    have rc : r^2*C≤2*γ := by
      have K:=Nat.mul_le_mul_left (r^2) hCcap.le
      have J:=Nat.mul_le_mul_left 2 hγ
      calc
        _≤r^2*(2*r^4):=K
        _=2*r^6:=by ring
        _≤_:=J
    have I: r^2*(D*B)≤2*(β*γ) := by
      have K:=Nat.mul_le_mul hD rb
      nlinarith only[K]
    have J: r^2*(A*C)≤4*(β*γ) := by
      have K:=Nat.mul_le_mul hA rc
      nlinarith only[K]
    dsimp[E]
    nlinarith only[I,J]
  have hDvd := (joint_content235 A D U b g B C P (pMinus174 W) (pPlus174 W)
    hb hg hC hUb hPhiW hSigW).2.2
  change b*g∣(U.gcd C)*E*L at hDvd
  have hv:0 < v:=Nat.div_gcd_pos_of_pos_right a hb
  have hw:0 < w:=Nat.div_gcd_pos_of_pos_right d hg
  have hL:0 < L:=Nat.lcm_pos hv hw
  have hE:0 < E:=by
    by_contra! hz
    have hzero:E=0:=by omega
    rw[hzero,mul_zero,zero_mul] at hDvd
    -- A positive predecessor coefficient follows directly from its moment.
    have J:0 < a*P:=by nlinarith only[hPhiW,hB]
    have ha:0 < A:=by
      by_contra! hA0
      have hz:A=0:=by omega
      simp[a,hz] at J
    have H:0 < A*C:=Nat.mul_pos ha hC
    dsimp[E] at hzero
    omega
  have hGCD:0 < U.gcd C:=Nat.gcd_pos_of_pos_right U hC
  have hCross:b*g≤(U.gcd C)*E*L:=Nat.le_of_dvd (by positivity) hDvd
  have hBg:β*γ*U^2≤2*(b*g):=by
    have H:U≤pPlus174 V:=hPG
    have K:=Nat.mul_le_mul hHalfV H
    have J:=Nat.mul_le_mul_left (β*γ) K
    dsimp[b,g]
    nlinarith only[J]
  have hBound:r^2*U^2≤12*(U.gcd C)*L := by
    have I:=Nat.mul_le_mul_left (r^2) hBg
    have J:=Nat.mul_le_mul_left (2*r^2) hCross
    have K:=Nat.mul_le_mul_right ((U.gcd C)*L) hEH
    have H:(β*γ)*(r^2*U^2)≤(β*γ)*(12*(U.gcd C)*L):=by nlinarith only[I,J,K]
    exact Nat.le_of_mul_le_mul_left H (Nat.mul_pos hβ0 hγ0)
  have hpI:(a:ℤ)*P=(b:ℤ)*pMinus174 W+B:=by exact_mod_cast hPhiW
  have hsI':(g:ℤ)*pPlus174 W=(d:ℤ)*P+C:=by exact_mod_cast hSigW
  have hsI:(d:ℤ)*P=(g:ℤ)*pPlus174 W+(-(C:ℤ)):=by linarith
  have Rp:=signed_moment_residue234 a b P (pMinus174 W) B hb hpI
  have Rs:=signed_moment_residue234 d g P (pPlus174 W) (-(C:ℤ)) hg hsI
  have hRes : P%L=z:=by
    have J:=combined_residue235 v w P hv hw
    change P%v=productResidue234 a b B at Rp
    change P%w=productResidue234 d g (-(C:ℤ)) at Rs
    rw[Rp,Rs] at J
    exact J
  have hRecover (H:12*(U.gcd C)*P < r^2*U^2):P < L ∧ P=z:=by
    have J:=H.trans_le hBound
    have hlt:=Nat.lt_of_mul_lt_mul_left J
    refine ⟨hlt,?_⟩
    rwa[Nat.mod_eq_of_lt hlt] at hRes
  change U.Coprime b ∧ b*g∣(U.gcd C)*E*L ∧ r^2*U^2≤12*(U.gcd C)*L ∧ P%L=z ∧ _
  have hFree : (∀ t∈V,¬t∣C) → P≤U^2 → P < L ∧ P=z := by
    intro hn hP
    have J : U.Coprime C := Nat.coprime_prod_left_iff.mpr
      (fun t ht=>((h t (hV ht)).1.coprime_iff_not_dvd).mpr (hn t ht))
    have hr2 : 12 < r^2:=by
      have I:(4:ℕ)^2≤r^2:=Nat.pow_le_pow_left (by omega) _
      norm_num at I
      omega
    have H:=Nat.mul_lt_mul_of_pos_right hr2 (show 0 < U^2 by positivity)
    apply hRecover
    rw[J.gcd_eq_one,mul_one]
    exact (Nat.mul_le_mul_left 12 hP).trans_lt H
  have hAll : 24*r^2*P < U^2 → P < L ∧ P=z := by
    intro H
    have K : U.gcd C≤C:=Nat.le_of_dvd hC (Nat.gcd_dvd_right U C)
    have J:=Nat.mul_le_mul_right (12*P) (K.trans hCcap.le)
    have T:=Nat.mul_lt_mul_of_pos_left H (show 0 < r^2 by positivity)
    apply hRecover
    nlinarith only[J,T]
  refine ⟨hUb,hDvd,hBound,hRes,hRecover,hFree,hAll,?_⟩
  intro T hT hTop hBot
  refine ⟨?_,?_⟩
  · intro hCount
    exact hAll (cubic_card235 V W r T hr hT hTop hBot hCount hPW)
  · intro hNo hCount
    exact hFree hNo (cubic_card_free235 V W T (by omega) hTop hBot hCount)


/-- All two-prime tails satisfy the exact reconstruction certificate. -/
theorem reconstruct175 {u r s p q m:ℕ}(hr:r.Prime)(hs:s.Prime)(hrs:r≠s)
    (hp:p.Prime)(hq:q.Prime)(hrp:r < p)(hpq:p < q)(hR:4096≤r)
    (hm:1 < m)(he:∀ t∈m.primeFactors,m.factorization t=1)
    (hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m)
    (hab:u+6=r^2*s)(hPhi:(u+6).totient=u.totient+12)(hSig:σ 1 (u+6)=σ 1 u+4):
    ∃ B:ℕ,0 < B ∧ B < r ∧ B*(p*q)=carrier152 r ∧
      TailRules175 m.primeFactors ((r-1)*(p*q)) (beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (gamma154 r p q) (sigmaCarrier154 r) ∧
      TripleRules205 m.primeFactors ((r-1)*(p*q)) (beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (gamma154 r p q) (sigmaCarrier154 r) ∧
      BaseRules211 m.primeFactors r p q B ∧ PrefixRules213 m.primeFactors r p q B ∧
      MaximalRules215 m.primeFactors ((r-1)*(p*q)) (beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (gamma154 r p q) (sigmaCarrier154 r) ∧
      TripleSearch231 m.primeFactors ((r-1)*(p*q)) (beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (gamma154 r p q) (sigmaCarrier154 r) ∧
      ComplementRecovery234 m.primeFactors ((r-1)*(p*q)) (beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (gamma154 r p q) (sigmaCarrier154 r) ∧
      CubicRecovery235 m.primeFactors r ((r-1)*(p*q)) (beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (gamma154 r p q) (sigmaCarrier154 r) := by
  obtain ⟨B,hB,hBr,hBM,_,hP,hS⟩:=broad_carrier158 hr hs hrs hR hp hq hrp hpq hm hcp hcq hU hab hPhi hSig
  have hm0:m≠0:=by omega
  have hβr:r≤beta154 r p q:=by
    have I:1≤(p-1)*(q-1):=Nat.mul_pos (by have:=hp.two_le;omega) (by have:=hq.two_le;omega)
    have J:=Nat.mul_le_mul_left r I
    dsimp[beta154];nlinarith only[J]
  have hγ6:r^6≤gamma154 r p q:=by
    have I:r^2≤p^2+p+1:=(Nat.pow_le_pow_left hrp.le 2).trans (by omega)
    have J:r^2≤q^2+q+1:=(Nat.pow_le_pow_left (by omega:r≤q) 2).trans (by omega)
    have H:=Nat.mul_le_mul_left (r^2) (Nat.mul_le_mul I J)
    dsimp[gamma154];nlinarith only[H]
  have hCγ:sigmaCarrier154 r < gamma154 r p q:=by
    have I:2*r^4 < r^6:=by
      have J:2 < r^2:=by have H:(2:ℕ)^2≤r^2:=Nat.pow_le_pow_left (by omega) _;norm_num at H;omega
      have H:=Nat.mul_lt_mul_of_pos_right J (pow_pos hr.pos 4)
      nlinarith only[H]
    exact ((sigmaCarrier_bound156 hR).2.trans I).trans_le hγ6
  have hTwo:∀ t∈m.primeFactors,2≤t:=fun t ht=>(Nat.prime_of_mem_primeFactors ht).two_le
  obtain ⟨hMP,hMS⟩:=squarefree_moments154 hm0 he
  have hProd:pProd174 m.primeFactors=m:=product156 hm0 he
  have hPhiEq:(r-1)*(p*q)*pProd174 m.primeFactors=beta154 r p q*pMinus174 m.primeFactors+B:=by
    have hMP' : pMinus174 m.primeFactors=m.totient:=hMP.symm
    rw[hProd,hMP'];exact hP
  have hSigmaEq:gamma154 r p q*pPlus174 m.primeFactors=(r^2+r+1)*(p*q)^2*pProd174 m.primeFactors+sigmaCarrier154 r:=by
    have hMS' : pPlus174 m.primeFactors=σ 1 m:=hMS.symm
    rw[hProd,hMS'];exact hS
  have hTriple := triple_rules205 _ _ _ _ _ _ _ hTwo (Nat.mul_pos (by omega) (Nat.mul_pos hp.pos hq.pos)) hB (hBr.trans_le hβr)
      (sigmaCarrier_bound156 hR).1 hCγ hPhiEq hSigmaEq
  have hp2:2 ≤ p-1:=by omega
  have hq2:2 ≤ q-1:=by omega
  have hβ4:4*r ≤ beta154 r p q:=by
    have L:=Nat.mul_le_mul hp2 hq2
    have K:=Nat.mul_le_mul_left r L
    dsimp[beta154];nlinarith only[K]
  have hβ2:2*B < beta154 r p q:=by omega
  have hW:p*q ≥ r:=by
    have H:=Nat.mul_le_mul hrp.le hq.one_le
    simpa using H
  have hAβ:beta154 r p q+2*B ≤ 2*((r-1)*(p*q)):=by
    have J:=Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1)
    have K:=Nat.mul_le_mul_left r J
    have E:=Nat.sub_add_cancel hr.one_le
    have P:r ≤ p*q:=hW
    have Q:2 ≤ r-2:=by omega
    have G:=Nat.mul_le_mul Q P
    have R:r*(p*q)+(r-2)*(p*q)=2*((r-1)*(p*q)):=by
      rw[←Nat.add_mul,show r+(r-2)=2*(r-1) by omega]
      ring
    dsimp[beta154]
    nlinarith only[K,hBr,G,R]
  have hHalf:pProd174 m.primeFactors≤2*pMinus174 m.primeFactors:=by
    have I:=Nat.mul_le_mul_right (pProd174 m.primeFactors) hAβ
    have W:1 ≤ pProd174 m.primeFactors:=by rw[hProd];omega
    have K:=Nat.mul_le_mul_left (2*B) W
    have L:beta154 r p q*pProd174 m.primeFactors ≤
        beta154 r p q*(2*pMinus174 m.primeFactors):=by
      nlinarith only[I,K,hPhiEq]
    exact Nat.le_of_mul_le_mul_left L (lt_of_lt_of_le hr.pos hβr)
  have hPrimeAbove : ∀ t∈m.primeFactors,t.Prime ∧ r < t := by
    intro t ht
    exact ⟨Nat.prime_of_mem_primeFactors ht,cofactor_above213 hR hrp hpq hm0 hBr he hP t ht⟩
  have hβ3:r^3≤beta154 r p q:=by
    have H:=Nat.mul_le_mul (show r≤p-1 by omega) (show r≤q-1 by omega)
    have J:=Nat.mul_le_mul_left r H
    dsimp[beta154]
    nlinarith only[J]
  have hPQ2:p*q≤2*((p-1)*(q-1)):=by
    have hp4:4≤p:=by omega
    have hq4:4≤q:=by omega
    have I:=Nat.mul_le_mul (show 2≤p-2 by omega) (show 2≤q-2 by omega)
    zify [show 1≤p by omega,show 1≤q by omega,show 2≤p by omega,show 2≤q by omega] at I ⊢
    nlinarith only[I]
  have hA2:(r-1)*(p*q)≤2*beta154 r p q:=by
    have I:=Nat.mul_le_mul_left r hPQ2
    have J:=Nat.mul_le_mul_right (p*q) (Nat.sub_le r 1)
    dsimp[beta154]
    nlinarith only[I,J]
  have hD2:(r^2+r+1)*(p*q)^2≤2*gamma154 r p q:=by
    have R : r^2+r+1≤2*r^2 := by
      have I:=Nat.mul_le_mul_right r (show 2≤r by omega)
      nlinarith only[I,hr.pos]
    have K:(p*q)^2≤(p^2+p+1)*(q^2+q+1):=by
      have J:=Nat.mul_le_mul (show p^2≤p^2+p+1 by omega) (show q^2≤q^2+q+1 by omega)
      nlinarith only[J]
    have I:=Nat.mul_le_mul R K
    dsimp[gamma154]
    nlinarith only[I]
  have hCubic := cubic_recovery235 _ r _ _ _ _ _ _ hR hPrimeAbove hB hBr
    (sigmaCarrier_bound156 hR).1 (sigmaCarrier_bound156 hR).2 hβ3 hγ6 hA2 hD2 hHalf hPhiEq hSigmaEq
  exact ⟨B,hB,hBr,hBM,tail_rules175 _ _ _ _ _ _ _ hTwo hB (hBr.trans_le hβr) (sigmaCarrier_bound156 hR).1 hCγ hPhiEq hSigmaEq,
    hTriple,base_rules211 hr hs hrs hp hq hpq.ne hR hm0 he hcp hcq hU hab hPhi hB hBr,
    prefix_rules213 hR hp hq hrp hpq hm0 hcp hcq he hB hBr hBM hP hS,
    maximal_rules215 _ _ _ _ _ _ _ hTriple,
    triple_search_rules231 _ _ _ _ _ _ _ hTwo (Nat.mul_pos (by omega) (Nat.mul_pos hp.pos hq.pos)) hB (hBr.trans_le hβr)
      (sigmaCarrier_bound156 hR).1 hCγ hPhiEq hSigmaEq,
    complement_recovery234 _ _ _ _ _ _ _ hTwo hB (sigmaCarrier_bound156 hR).1 hβ2 hCγ hHalf hPhiEq hSigmaEq,hCubic⟩

end Pair78
namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R95
open scoped BigOperators ArithmeticFunction.sigma
open ArithmeticFunction

private def TailSector175 (u r j d:ℕ):Prop :=
  j=1 ∧ d=1 ∧ 4096≤r ∧ ∃ p q m:ℕ,
    p.Prime ∧ q.Prime ∧ r < p ∧ p < q ∧ m≠0 ∧
    p.Coprime m ∧ q.Coprime m ∧ u=p^2*q^2*m ∧
    (∀ t∈m.primeFactors,m.factorization t=1)

def H1 : Prop :=
  ∀ u r s j d : ℕ, Odd u → 1 < u →
    r.Prime → s.Prime → r≠s → r%4=3 → s%8=3 →
    1≤j → d%4=1 → u+6=r^(2*j)*s^d →
    (u+6).totient=u.totient+12 → σ 1 (u+6)=σ 1 u+4 →
    3≤(u.primeFactors.filter fun q=>Odd (u.factorization q)).card →
    ¬TailSector175 u r j d → False

def H2 : Prop :=
  ∀ u r s j d : ℕ, Odd u → 1 < u →
    r.Prime → s.Prime → r≠s → r%4=3 → s%8=3 →
    1≤j → d%4=1 → u+6=r^(2*j)*s^d →
    (u+6).totient=u.totient+12 → σ 1 (u+6)=σ 1 u+4 →
    3≤(u.primeFactors.filter fun q=>Odd (u.factorization q)).card →
    TailSector175 u r j d →
    (∃ p q m B:ℕ,p.Prime ∧ q.Prime ∧ r < p ∧ p < q ∧ 1 < m ∧
      p.Coprime m ∧ q.Coprime m ∧ u=p^2*q^2*m ∧
      (∀ t∈m.primeFactors,m.factorization t=1) ∧
      0 < B ∧ B < r ∧ B*(p*q)=Pair78.carrier152 r ∧
      Pair78.TailRules175 m.primeFactors ((r-1)*(p*q)) (Pair78.beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (Pair78.gamma154 r p q) (Pair78.sigmaCarrier154 r) ∧
      Pair78.TripleRules205 m.primeFactors ((r-1)*(p*q)) (Pair78.beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (Pair78.gamma154 r p q) (Pair78.sigmaCarrier154 r) ∧
      Pair78.BaseRules211 m.primeFactors r p q B ∧ Pair78.PrefixRules213 m.primeFactors r p q B ∧
      Pair78.MaximalRules215 m.primeFactors ((r-1)*(p*q)) (Pair78.beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (Pair78.gamma154 r p q) (Pair78.sigmaCarrier154 r) ∧
      Pair78.TripleSearch231 m.primeFactors ((r-1)*(p*q)) (Pair78.beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (Pair78.gamma154 r p q) (Pair78.sigmaCarrier154 r) ∧
      Pair78.ComplementRecovery234 m.primeFactors ((r-1)*(p*q)) (Pair78.beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (Pair78.gamma154 r p q) (Pair78.sigmaCarrier154 r) ∧
      Pair78.CubicRecovery235 m.primeFactors r ((r-1)*(p*q)) (Pair78.beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (Pair78.gamma154 r p q) (Pair78.sigmaCarrier154 r)) → False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1.H2 := by
  intro outside inside u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc
  by_cases h:TailSector175 u r j d
  · have H:=h
    obtain ⟨hj1,hd1,hR,p,q,m,hp,hq,hrp,hpq,hm0,hcp,hcq,hU,he⟩:=H
    have hCard:=Pair78.cofactor_card156 hp.pos hq.pos hm0 hU hc
    have hm8:=Pair78.cofactor_size158 hm0 he hCard
    have hm:1 < m:=by omega
    have hab':u+6=r^2*s:=by simpa[hj1,hd1] using hab
    obtain ⟨B,hB,hBr,hBM,hRules,hTriple,hBase,hPrefix,hMax,hSearch,hRecovery,hCubic⟩:=Pair78.reconstruct175 hr hs hrs hp hq hrp hpq hR hm he hcp hcq hU hab' hphi hsig
    exact inside u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc h
      ⟨p,q,m,B,hp,hq,hrp,hpq,hm,hcp,hcq,hU,he,hB,hBr,hBM,hRules,hTriple,hBase,hPrefix,hMax,hSearch,hRecovery,hCubic⟩
  · exact outside u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc h

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R95
