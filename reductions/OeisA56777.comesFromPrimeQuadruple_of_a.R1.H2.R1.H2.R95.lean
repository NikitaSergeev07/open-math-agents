import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1
/-
Exact elimination of any two missing squarefree cofactor primes in the large ordered two-square sector of A056777. Credit: @para1lel PR #355576, @eruannaarte PR #400643 for the
overlapping two-square shape and residue bounds. Prior local carrier and
dyadic-support lemmas are rederived here, not claimed as new. The new argument uses the two moment equations to eliminate the two deleted primes, giving a positive determinant, exact sum and product, a square discriminant and uniqueness for every pair deletion. New: three omitted primes >=3 yield two exact symmetric moment identities and a strictly positive constant resultant. The last-pair determinant, a quadratic in the first omitted prime, divides that resultant. For each divisor at most two first-prime candidates exist (then the last pair is determined by the earlier certificate). The three strictly ordered positive complementary determinants also multiply to the resultant divided by e*c exactly, with strict cubic bounds for the extreme factors; this is a fixed product-based sieve rather than three independent divisor tests. The exact gcd of the linear content is removed from each determinant, giving primitive slope congruences, pairwise gcd gap divisibility, and a joint pair/triple Vandermonde divisibility at the reduced resultant. A common factor of the product coefficients is automatically squared in the linear content, so the upper base r removes at least r^4 from the resultant. Exact upper-prime content: the upper base r never divides lower u or its totient, so for each missing prime the linear content has r-adic exponent exactly two, the determinant and its gcd content exactly one, and the primitive determinant is coprime to r. Also (Q-U)/(r*g) is an r-unit, and the reduced resultant R0 has exactly the r-adic valuation of c; since its primitive divisors avoid r, at least an additional r³ can be removed from R0 (total r⁷). No finite global cutoff or full proof is claimed.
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
      BaseRules211 m.primeFactors r p q B := by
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
  exact ⟨B,hB,hBr,hBM,tail_rules175 _ _ _ _ _ _ _ hTwo hB (hBr.trans_le hβr) (sigmaCarrier_bound156 hR).1 hCγ hPhiEq hSigmaEq,
    triple_rules205 _ _ _ _ _ _ _ hTwo (Nat.mul_pos (by omega) (Nat.mul_pos hp.pos hq.pos)) hB (hBr.trans_le hβr)
      (sigmaCarrier_bound156 hR).1 hCγ hPhiEq hSigmaEq,
    base_rules211 hr hs hrs hp hq hpq.ne hR hm0 he hcp hcq hU hab hPhi hB hBr⟩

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
      Pair78.BaseRules211 m.primeFactors r p q B) → False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1.H2 := by
  intro outside inside u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc
  by_cases h:TailSector175 u r j d
  · have H:=h
    obtain ⟨hj1,hd1,hR,p,q,m,hp,hq,hrp,hpq,hm0,hcp,hcq,hU,he⟩:=H
    have hCard:=Pair78.cofactor_card156 hp.pos hq.pos hm0 hU hc
    have hm8:=Pair78.cofactor_size158 hm0 he hCard
    have hm:1 < m:=by omega
    have hab':u+6=r^2*s:=by simpa[hj1,hd1] using hab
    obtain ⟨B,hB,hBr,hBM,hRules,hTriple,hBase⟩:=Pair78.reconstruct175 hr hs hrs hp hq hrp hpq hR hm he hcp hcq hU hab' hphi hsig
    exact inside u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc h
      ⟨p,q,m,B,hp,hq,hrp,hpq,hm,hcp,hcq,hU,he,hB,hBr,hBM,hRules,hTriple,hBase⟩
  · exact outside u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc h

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R95
