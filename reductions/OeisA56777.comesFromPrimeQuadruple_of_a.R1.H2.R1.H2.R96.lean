import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1
/-!
Constructive finite-height reduction for the large ordered two-square sector
of A056777. Credit: @para1lel PR #355576, @eruannaarte PR #400643 for the
overlapping two-square shape and residue bounds. Prior local carrier and
dyadic-support lemmas are rederived here, not claimed as new. The new
argument shows every proper subproduct stays strictly below both moment
crossing thresholds and gives an explicit upper bound on the least remaining
prime using its positive integer deficit; induction yields finite total height
at every fixed upper base. R238 reuses the explicit CRT and common-content proof from R95/R235. The actual
cross residual has factor pq coprime to both original moduli, and its quotient
is the fixed quartic times 2r. The near-unit predecessor ratio, 3-divisibility
of the sigma carrier and lower hyperbola prove 181629 U^2 <= 2178 L, hence
L > 83 U^2, for every known prefix product U and joint CRT period L. Thus the
largest ceil(k/3) primes recover the whole omitted product even when selected
primes divide the carrier, removing R235's extra-prime condition. Any carrier
divisor coprime to U further improves the scaled bound. The maximal such divisor
is computed from the carrier prime powers, and an adaptive extra-slot criterion
allows fewer selected primes whenever the exact modulus budget pays for them.
R239 further exploits every omitted prime being 1 modulo 3 and odd.
Credit PR #248199 for the related combined 24^k divisibility; here the
separate residue-class multipliers are inserted into the explicit CRT.
Guess the number h of omitted primes 1 modulo 4 and l of primes 3 modulo 4.
The two exact moments have mandatory respective divisors 12^h*6^l and
2^h*4^l, of combined product 24^(h+l). Incorporating them before
solving the congruences multiplies the guaranteed recovery lower bound
by 24^(h+l), and improves the adaptive extra-slot criterion accordingly.
The omitted product additionally has residue 7^l modulo 12.
No finite global cutoff or full proof is claimed.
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
    change W*((r-1)*W*m)=W*(r*(p-1)*(q-1)*m.totient+B)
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
    rw[hU,isMultiplicative_sigma.map_mul_of_coprime hCM,isMultiplicative_sigma.map_mul_of_coprime hPQ,hS0 p hp,hS0 q hq] <;> rfl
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

private def dyadicCarrier158 (r:ℕ):ℕ:=r^4+4*r^2+7*r+6

/-- The dyadic support cap is derived here directly from the two
cofactor moment equations. No external classification is assumed. -/
theorem dyadic_cap158 {r p q m B:ℕ} (hr:Odd r) (hp:Odd p) (hq:Odd q)
    (hR:1 ≤ r) (hm:m ≠ 0) (hOdd:Odd m) (he:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hBM:B*(p*q)=carrier152 r)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    2^m.primeFactors.card ∣ dyadicCarrier158 r := by
  let k:=m.primeFactors.card
  let W:=p*q
  let D:=r^2+r+1
  let C:=dyadicCarrier158 r
  obtain ⟨hPh,hSig⟩:=squarefree_moments154 hm he
  have hTO (t:ℕ)(ht:t ∈ m.primeFactors):Odd t:=hOdd.of_dvd_nat (Nat.dvd_of_mem_primeFactors ht)
  have hPhi:2^k ∣ m.totient:=by
    rw[hPh]
    have J:=Finset.prod_dvd_prod_of_dvd (fun _=>2) (fun t:ℕ=>t-1)
      (fun t ht=>by have E:=Nat.odd_iff.mp (hTO t ht);omega)
    simpa only[Finset.prod_const,k] using J
  have hSigD:2^k ∣ σ 1 m:=by
    rw[hSig]
    have J:=Finset.prod_dvd_prod_of_dvd (fun _=>2) (fun t:ℕ=>t+1)
      (fun t ht=>by have E:=Nat.odd_iff.mp (hTO t ht);omega)
    simpa only[Finset.prod_const,k] using J
  have hR2:2 ∣ r-1:=by have J:=Nat.odd_iff.mp hr;omega
  have hp2:2 ∣ p-1:=by have J:=Nat.odd_iff.mp hp;omega
  have hB2:2 ∣ beta154 r p q:=by
    unfold beta154
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp2 _) _
  have hLeft:2*2^k ∣ (r-1)*(gamma154 r p q*σ 1 m):=
    Nat.mul_dvd_mul hR2 (dvd_mul_of_dvd_right hSigD _)
  have hRight:2*2^k ∣ D*W*beta154 r p q*m.totient:=by
    have E:=Nat.mul_dvd_mul hB2 hPhi
    simpa only[mul_assoc] using (dvd_mul_of_dvd_right E (D*W))
  have hConst:(r-1)*sigmaCarrier154 r+D*carrier152 r=2*r*C:=by
    dsimp[D,C,dyadicCarrier158,sigmaCarrier154,carrier152]
    zify[hR]
    ring
  have hId:(r-1)*(gamma154 r p q*σ 1 m)=D*W*beta154 r p q*m.totient+2*r*C:=by
    change (r-1)*W*m=beta154 r p q*m.totient+B at hP
    change gamma154 r p q*σ 1 m=D*W^2*m+sigmaCarrier154 r at hS
    change B*W=carrier152 r at hBM
    have I:=congrArg (fun x:ℕ=>D*W*x) hP
    have J:=congrArg (fun x:ℕ=>(r-1)*x) hS
    have K:=congrArg (fun x:ℕ=>D*x) hBM
    nlinarith only[I,J,K,hConst]
  have hDv:2*2^k ∣ 2*(r*C):=by
    have Z:=Nat.dvd_sub hLeft hRight
    rw[hId,Nat.add_sub_cancel_left] at Z
    simpa only[mul_assoc] using Z
  have hRC:2^k ∣ r*C:=(Nat.mul_dvd_mul_iff_left (by decide:0  <  2)).mp hDv
  have hCp:(2^k).Coprime r:=hr.coprime_two_left.pow_left _
  exact hCp.dvd_of_dvd_mul_left hRC

theorem dyadic_log158 {r k:ℕ} (hR:4096 ≤ r) (hD:2^k ∣ dyadicCarrier158 r):
    k  <  4*Nat.clog 2 r+2 := by
  have hF0:0  <  dyadicCarrier158 r:=by unfold dyadicCarrier158;omega
  have hF:dyadicCarrier158 r  <  4*r^4:=by
    have R1:=Nat.mul_le_mul_right r hR
    have R2:=Nat.mul_le_mul_right (r^2) hR
    have R3:=Nat.mul_le_mul_right (r^3) hR
    unfold dyadicCarrier158
    nlinarith only[R1,R2,R3,hR]
  have hQ:=Nat.le_pow_clog (by decide:1  <  2) r
  have hQ4:=Nat.pow_le_pow_left hQ 4
  have hQ42:=Nat.mul_le_mul_left 4 hQ4
  have hPow:4*(2^Nat.clog 2 r)^4=2^(4*Nat.clog 2 r+2):=by
    rw[←pow_mul,show Nat.clog 2 r*4=4*Nat.clog 2 r by omega,pow_add]
    norm_num
    ring
  apply (Nat.pow_lt_pow_iff_right (by decide:1  <  2)).mp
  exact (Nat.le_of_dvd hF0 hD).trans_lt (hF.trans_le (hQ42.trans_eq hPow))


end Pair78
namespace Pair78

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

/-- Exact product form of the union bound on the reciprocal losses. -/
theorem prod_loss174 (S:Finset ℕ)(t:ℕ)(h2:∀ v∈S,2≤v)(h:∀ v∈S,t≤v):
    t*pProd174 S≤t*pMinus174 S+S.card*pProd174 S:=by
  induction S using Finset.induction_on with
  | empty => simp[pProd174,pMinus174]
  | @insert a S ha ih =>
    have hA:=h2 a (Finset.mem_insert_self _ _)
    have hTa:=h a (Finset.mem_insert_self _ _)
    have H:=ih (fun v hv=>h2 v (Finset.mem_insert_of_mem hv)) (fun v hv=>h v (Finset.mem_insert_of_mem hv))
    have I:=Nat.mul_le_mul_left (a-1) H
    have J:=Nat.mul_le_mul_right (pProd174 S) hTa
    have K:=Nat.mul_le_mul_right (S.card*pProd174 S) (Nat.sub_le a 1)
    change t*(∏ v∈insert a S,v)≤t*(∏ v∈insert a S,(v-1))+(insert a S).card*(∏ v∈insert a S,v)
    rw[Finset.prod_insert ha,Finset.prod_insert ha,Finset.card_insert_of_notMem ha]
    change t*(a*pProd174 S)≤t*((a-1)*pMinus174 S)+(S.card+1)*(a*pProd174 S)
    zify[show 1≤a by omega] at I J K ⊢
    nlinarith only[I,J,K]

/-- At every proper prefix, the exact positive deficit controls the next
least prime. This is the upper counterpart to the earlier slope lower bound. -/
theorem prefix_next174 (S:Finset ℕ)(A β B M F t:ℕ)
    (h:∀ v∈S,2≤v)(hn:S.Nonempty)(hF:0<F)(hB:0<B)(hBβ:B<β)
    (ht:t∈S)(hMin:∀ v∈S,t≤v)
    (hEq:A*M*pProd174 S=β*F*pMinus174 S+B):
    0<β*F-A*M ∧ (β*F-A*M)*t<β*F*S.card:=by
  let d:=β*F-A*M
  have hNeg:=prefix_phi174 S A β B M F h hn hF hBβ hEq
  have hd:0<d:=Nat.sub_pos_of_lt hNeg
  have hE:d+A*M=β*F:=Nat.sub_add_cancel hNeg.le
  have hMul:=congrArg (fun z:ℕ=>z*pProd174 S) hE
  have hId:β*F*pProd174 S=β*F*pMinus174 S+B+d*pProd174 S:=by
    nlinarith only[hMul,hEq]
  have hLoss:=Nat.mul_le_mul_left (β*F) (prod_loss174 S t h hMin)
  have hScale:=congrArg (fun z:ℕ=>t*z) hId
  have ht0:0<t:=by have:=h t ht;omega
  have hStrict:=Nat.mul_pos ht0 hB
  have hI:pProd174 S*(d*t)<pProd174 S*(β*F*S.card):=by
    nlinarith only[hLoss,hScale,hStrict]
  exact ⟨hd,Nat.lt_of_mul_lt_mul_left hI⟩

/-- All solutions of the exact first moment with positive small residual
have a uniform constructive height bound at fixed coefficients and support. -/
theorem finite_product174 (A β B K:ℕ)(hB:0<B)(hBβ:B<β)
    (S:Finset ℕ)(h:∀ v∈S,2≤v)(hK:S.card≤K)
    (M F:ℕ)(hM:0<M)(hF:0<F)(hFM:F≤M)
    (hEq:A*M*pProd174 S=β*F*pMinus174 S+B):
    M*pProd174 S≤(β*K)^(2^S.card-1)*M^(2^S.card):=by
  induction S using Finset.strongInductionOn generalizing M F with
  | _ S ih =>
    by_cases hE:S=∅
    · subst S; simp[pProd174]
    have hn:S.Nonempty:=Finset.nonempty_iff_ne_empty.mpr hE
    let t:=S.min' hn
    have ht:t∈S:=Finset.min'_mem _ _
    have ht2:=h t ht
    have hMin:∀ v∈S,t≤v:=fun v hv=>Finset.min'_le S v hv
    let R:=S.erase t
    have hR:R⊂S:=Finset.erase_ssubset ht
    have hRsub:R⊆S:=hR.1
    have hCard:S.card=R.card+1:=by dsimp[R];rw[Finset.card_erase_of_mem ht];have:=Finset.card_pos.mpr hn;omega
    obtain ⟨hProd,hMinus,_⟩:=prod_erase174 S t ht
    change pProd174 S=t*pProd174 R at hProd
    change pMinus174 S=(t-1)*pMinus174 R at hMinus
    obtain ⟨hd,hNext⟩:=prefix_next174 S A β B M F t h hn hF hB hBβ ht hMin hEq
    have htLe:t≤(β*K)*M:=by
      have I:t≤(β*F-A*M)*t:=by simpa using Nat.mul_le_mul_right t (show 1≤β*F-A*M by omega)
      have J:β*F*S.card≤β*M*K:=Nat.mul_le_mul (Nat.mul_le_mul_left β hFM) hK
      nlinarith only[I,hNext,J]
    have hMP:M*t≤(β*K)*M^2:=by
      have I:=Nat.mul_le_mul_left M htLe
      nlinarith only[I]
    have hEqR:A*(M*t)*pProd174 R=β*(F*(t-1))*pMinus174 R+B:=by
      rw[hProd,hMinus] at hEq
      nlinarith only[hEq]
    have hM':0<M*t:=Nat.mul_pos hM (by omega)
    have hF':0<F*(t-1):=Nat.mul_pos hF (by omega)
    have hFM':F*(t-1)≤M*t:=Nat.mul_le_mul hFM (Nat.sub_le _ _)
    have H:=ih R hR (fun v hv=>h v (hRsub hv)) (by omega:R.card≤K)
      (M*t) (F*(t-1)) hM' hF' hFM' hEqR
    rw[hProd,hCard,←mul_assoc]
    apply H.trans
    have J:=Nat.mul_le_mul_left ((β*K)^(2^R.card-1))
      (Nat.pow_le_pow_left hMP (2^R.card))
    apply J.trans_eq
    let Q:=β*K
    let n:=R.card
    change Q^(2^n-1)*(Q*M^2)^(2^n)=Q^(2^(n+1)-1)*M^(2^(n+1))
    have hp:0<(2:ℕ)^n:=by positivity
    calc
      Q^(2^n-1)*(Q*M^2)^(2^n)=Q^(2^n-1)*(Q^(2^n)*(M^2)^(2^n)):=congrArg (fun z : ℕ=>Q^(2^n-1)*z) (mul_pow Q (M^2) (2^n))
      _=Q^((2^n-1)+2^n)*M^(2*2^n):=by rw[←pow_mul,←mul_assoc,←pow_add]
      _=Q^(2^(n+1)-1)*M^(2^(n+1)):=by
        rw[pow_succ (2:ℕ) n]
        have e1:(2^n-1)+2^n=2^n*2-1:=by omega
        have e2:2*2^n=2^n*2:=by ring
        rw[e1,e2]

end Pair78

namespace Pair78

/-- At the last missing prime there is no further search freedom:
both signed deficits determine the same prime by an exact linear equation. -/
theorem prefix_last174 (A β B D γ C M F G t:ℕ)
    (ht:2 ≤ t)(hF:0 < F)(hG:0 < G)(hBβ:B < β)(hCγ:C < γ)
    (hPhi:A*M*t=β*F*(t-1)+B)(hSig:γ*G*(t+1)=D*M*t+C):
    0 < β*F-A*M ∧ 0 < D*M-γ*G ∧
    (β*F-A*M)*t+B=β*F ∧ (D*M-γ*G)*t+C=γ*G:=by
  have hPhi':A*M*pProd174 {t}=β*F*pMinus174 {t}+B:=by
    simpa[pProd174,pMinus174] using hPhi
  have hSig':γ*G*pPlus174 {t}=D*M*pProd174 {t}+C:=by
    simpa[pProd174,pPlus174] using hSig
  have hA:=prefix_phi174 {t} A β B M F (by simpa using ht) (by simp) hF hBβ hPhi'
  have hD:=prefix_sigma174 {t} D γ C M G (by simpa using ht) (by simp) hG hCγ hSig'
  let d:=β*F-A*M
  let e:=D*M-γ*G
  have h1:d+A*M=β*F:=Nat.sub_add_cancel hA.le
  have h2:e+γ*G=D*M:=Nat.sub_add_cancel hD.le
  have I:=congrArg (fun z:ℕ=>z*t) h1
  have J:=congrArg (fun z:ℕ=>z*t) h2
  have K:=congrArg (fun z:ℕ=>β*F*z) (show t-1+1=t by omega)
  change 0 < d ∧ 0 < e ∧ d*t+B=β*F ∧ e*t+C=γ*G
  exact ⟨Nat.sub_pos_of_lt hA,Nat.sub_pos_of_lt hD,by nlinarith only[I,K,hPhi],by nlinarith only[J,hSig]⟩

end Pair78

namespace Pair78

/-- Keeping the entire product rather than linearizing it retains two
exact inequalities in the least remaining prime, valid for arbitrary
support size. -/
theorem prefix_ratios174 (S:Finset ℕ)(t:ℕ)(h2:∀ v∈S,2 ≤ v)(hMin:∀ v∈S,t ≤ v)
    (ht:2 ≤ t):
    (t-1)^S.card*pProd174 S ≤ t^S.card*pMinus174 S ∧
    t^S.card*pPlus174 S ≤ (t+1)^S.card*pProd174 S:=by
  constructor
  · have H:(∏ v∈S,(t-1)*v) ≤ ∏ v∈S,t*(v-1):=by
      apply Finset.prod_le_prod'
      intro v hv
      have hv2:=h2 v hv
      have htv:=hMin v hv
      zify[show 1 ≤ t by omega,show 1 ≤ v by omega]
      nlinarith only[htv]
    have E:=Finset.prod_mul_distrib (s:=S) (f:=fun _ : ℕ=>t-1) (g:=fun v : ℕ=>v)
    rw[Finset.prod_const] at E
    change (∏ v∈S,(t-1)*v)=(t-1)^S.card*pProd174 S at E
    rw[E] at H
    simpa only[Finset.prod_mul_distrib,Finset.prod_const,pMinus174] using H
  · have H:(∏ v∈S,t*(v+1)) ≤ ∏ v∈S,(t+1)*v:=by
      apply Finset.prod_le_prod'
      intro v hv
      have J:=hMin v hv
      nlinarith only[J]
    have E:=Finset.prod_mul_distrib (s:=S) (f:=fun _ : ℕ=>t+1) (g:=fun v : ℕ=>v)
    rw[Finset.prod_const] at E
    change (∏ v∈S,(t+1)*v)=(t+1)^S.card*pProd174 S at E
    rw[E] at H
    simpa only[Finset.prod_mul_distrib,Finset.prod_const,pPlus174] using H

/-- A least remaining prime must satisfy both nonlinear polynomial
bounds. They are sharper than the linear reciprocal-loss bound and
can be evaluated exactly by branch-and-bound. -/
theorem prefix_power174 (S:Finset ℕ)(A β B D γ C M F G t:ℕ)
    (h:∀ v∈S,2 ≤ v)(hn:S.Nonempty)(hF:0 < F)(hG:0 < G)
    (hB:0 < B)(hBβ:B < β)(hC:0 < C)(hCγ:C < γ)
    (ht:t∈S)(hMin:∀ v∈S,t ≤ v)
    (hPhi:A*M*pProd174 S=β*F*pMinus174 S+B)
    (hSig:γ*G*pPlus174 S=D*M*pProd174 S+C):
    (β*F-A*M)*t^S.card < β*F*(t^S.card-(t-1)^S.card) ∧
    (D*M-γ*G)*t^S.card < γ*G*((t+1)^S.card-t^S.card):=by
  let N:=pProd174 S
  let x:=t^S.card
  let y:=(t-1)^S.card
  let z:=(t+1)^S.card
  let d:=β*F-A*M
  let e:=D*M-γ*G
  have ht2:=h t ht
  have hx:0 < x:=pow_pos (by omega) _
  have hxy:y ≤ x:=Nat.pow_le_pow_left (Nat.sub_le _ _) _
  have hxz:x ≤ z:=Nat.pow_le_pow_left (by omega) _
  have hd:=prefix_phi174 S A β B M F h hn hF hBβ hPhi
  have he:=prefix_sigma174 S D γ C M G h hn hG hCγ hSig
  have hdId:d+A*M=β*F:=Nat.sub_add_cancel hd.le
  have heId:e+γ*G=D*M:=Nat.sub_add_cancel he.le
  obtain ⟨hRat1,hRat2⟩:=prefix_ratios174 S t h hMin ht2
  change y*N ≤ x*pMinus174 S at hRat1
  change x*pPlus174 S ≤ z*N at hRat2
  have hY:y+(x-y)=x:=Nat.add_sub_of_le hxy
  have hZ:x+(z-x)=z:=Nat.add_sub_of_le hxz
  constructor
  · have I:=Nat.mul_le_mul_left (β*F) hRat1
    have J:=congrArg (fun w:ℕ=>w*x) hPhi
    have K:=congrArg (fun w:ℕ=>w*(N*x)) hdId
    have H:=congrArg (fun w:ℕ=>w*(β*F*N)) hY
    have hPos:=Nat.mul_pos hB hx
    change A*M*N=β*F*pMinus174 S+B at hPhi
    -- the exact multiplied identity gives the strict inequality after cancellation
    have E:N*(d*x) < N*(β*F*(x-y)):=by
      change A*M*N*x=(β*F*pMinus174 S+B)*x at J
      nlinarith only[I,J,K,H,hPos]
    exact Nat.lt_of_mul_lt_mul_left E
  · have I:=Nat.mul_le_mul_left (γ*G) hRat2
    have J:=congrArg (fun w:ℕ=>w*x) hSig
    have K:=congrArg (fun w:ℕ=>w*(N*x)) heId
    have H:=congrArg (fun w:ℕ=>w*(γ*G*N)) hZ
    have hPos:=Nat.mul_pos hC hx
    have E:N*(e*x) < N*(γ*G*(z-x)):=by
      change γ*G*pPlus174 S*x=(D*M*N+C)*x at J
      nlinarith only[I,J,K,H,hPos]
    exact Nat.lt_of_mul_lt_mul_left E

end Pair78

namespace Pair78

/-- All proper subproducts remain strictly on the safe side of both
moment thresholds. The least missing prime lies below an explicit
rational ratio with the positive integer deficit as denominator. -/
private def PrefixRules174 (S:Finset ℕ)(A β B D γ C:ℕ):Prop :=
  ∀ U⊂S,
    A*pProd174 U < β*pMinus174 U ∧ γ*pPlus174 U < D*pProd174 U ∧
    (∀ t∈S\U,(∀ v∈S\U,t ≤ v)→
      (β*pMinus174 U-A*pProd174 U)*t  <  β*pMinus174 U*(S\U).card ∧
      (β*pMinus174 U-A*pProd174 U)*t^(S\U).card  < 
        β*pMinus174 U*(t^(S\U).card-(t-1)^(S\U).card) ∧
      (D*pProd174 U-γ*pPlus174 U)*t^(S\U).card  < 
        γ*pPlus174 U*((t+1)^(S\U).card-t^(S\U).card)) ∧
    (∀ t:ℕ,S\U={t}→
      (β*pMinus174 U-A*pProd174 U)*t+B=β*pMinus174 U ∧
      (D*pProd174 U-γ*pPlus174 U)*t+C=γ*pPlus174 U)

theorem prefix_rules174 (S:Finset ℕ)(A β B D γ C:ℕ)
    (h:∀ v∈S,2 ≤ v)(hB:0 < B)(hBβ:B < β)(hC0:0 < C)(hC:C < γ)
    (hPhi:A*pProd174 S=β*pMinus174 S+B)
    (hSig:γ*pPlus174 S=D*pProd174 S+C):
    PrefixRules174 S A β B D γ C:=by
  intro U hU
  let V:=S\U
  have hUnion:U∪V=S:=Finset.union_sdiff_of_subset hU.1
  have hDis:Disjoint U V:=Finset.disjoint_sdiff
  have hV:V.Nonempty:=Finset.sdiff_nonempty.mpr hU.2
  have hU2:∀ v∈U,2 ≤ v:=fun v hv=>h v (hU.1 hv)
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
  refine ⟨prefix_phi174 V A β B _ _ hV2 hV hF hBβ hPhi',
    prefix_sigma174 V D γ C _ _ hV2 hV hG hC hSig',?_,?_⟩
  · intro t ht hMin
    have H:=prefix_power174 V A β B D γ C _ _ _ t hV2 hV hF hG hB hBβ hC0 hC ht hMin hPhi' hSig'
    exact ⟨(prefix_next174 V A β B _ _ t hV2 hV hF hB hBβ ht hMin hPhi').2,H⟩
  · intro t hLast
    change V={t} at hLast
    have ht:t∈V:=by rw[hLast];simp
    have ht2:=hV2 t ht
    rw[hLast] at hPhi' hSig'
    simp only[pProd174,pMinus174,pPlus174,Finset.prod_singleton] at hPhi' hSig'
    exact (prefix_last174 A β B D γ C _ _ _ t ht2 hF hG hBβ hC hPhi' hSig').2.2

private def rootCap174 (r:ℕ):ℕ:=
  let K:=4*Nat.clog 2 r+2
  (r^4*K)^(2^K-1)

/-- For every fixed repeated upper base r the entire ordered two-square
sector has finite height, not merely a bound on the number of primes. -/
theorem finite_height174 {u r s p q m:ℕ}(hr:r.Prime)(hs:s.Prime)(hrs:r≠s)
    (hp:p.Prime)(hq:q.Prime)(hrp:r < p)(hpq:p < q)(hR:4096 ≤ r)(hu:Odd u)
    (hm:1 < m)(he:∀ t∈m.primeFactors,m.factorization t=1)
    (hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m)(hAB:u+6=r^2*s)
    (hPhi:(u+6).totient=u.totient+12)(hSig:σ 1 (u+6)=σ 1 u+4):
    let k:=m.primeFactors.card
    let W:=p*q
    ∃ B:ℕ,0 < B ∧ B < r ∧ B*W=carrier152 r ∧
      k < 4*Nat.clog 2 r+2 ∧ m ≤ (beta154 r p q*k)^(2^k-1) ∧
      m ≤ rootCap174 r ∧ u < r^6*rootCap174 r ∧ s ≤ r^4*rootCap174 r ∧
      PrefixRules174 m.primeFactors ((r-1)*W) (beta154 r p q) B
        ((r^2+r+1)*W^2) (gamma154 r p q) (sigmaCarrier154 r):=by
  dsimp only
  let S:=m.primeFactors
  let k:=S.card
  let K:=4*Nat.clog 2 r+2
  let W:=p*q
  let β:=beta154 r p q
  let γ:=gamma154 r p q
  let A:=(r-1)*W
  let D:=(r^2+r+1)*W^2
  let C:=sigmaCarrier154 r
  let cap:=rootCap174 r
  obtain ⟨B,hB,hBr,hBM,hGap,hP,hS⟩:=broad_carrier158 hr hs hrs hR hp hq hrp hpq hm hcp hcq hU hAB hPhi hSig
  have hm0:m≠0:=by omega
  have hOddR:Odd r:=hr.odd_of_ne_two (by omega)
  have hOddP:Odd p:=hp.odd_of_ne_two (by omega)
  have hOddQ:Odd q:=hq.odd_of_ne_two (by omega)
  have hOddM:Odd m:=hu.of_dvd_nat (by rw[hU];exact dvd_mul_left _ _)
  have hDy:=dyadic_cap158 hOddR hOddP hOddQ hr.one_le hm0 hOddM he hBM hP hS
  have hK:k < K:=dyadic_log158 hR hDy
  have hβr:r ≤ β:=by
    have I:1 ≤ (p-1)*(q-1):=Nat.mul_pos (by omega) (by omega)
    have J:=Nat.mul_le_mul_left r I
    dsimp[β,beta154];nlinarith only[J]
  have hBβ:B < β:=hBr.trans_le hβr
  have hW3:W < r^3:=by
    have I:W ≤ B*W:=by simpa using Nat.mul_le_mul_right W (show 1 ≤ B by omega)
    exact (I.trans_eq hBM).trans_lt (carrier_bound158 hR).2
  have hβ4:β ≤ r^4:=by
    have I:(p-1)*(q-1) ≤ W:=Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    have J:=Nat.mul_le_mul_left r I
    have L:=Nat.mul_lt_mul_of_pos_left hW3 hr.pos
    dsimp[β,beta154,W];dsimp[W] at J L
    nlinarith only[J,L]
  have hγ6:r^6 ≤ γ:=by
    have I:r^2 ≤ p^2+p+1:=(Nat.pow_le_pow_left hrp.le 2).trans (by omega)
    have J:r^2 ≤ q^2+q+1:=(Nat.pow_le_pow_left (by omega: r ≤ q) 2).trans (by omega)
    have H:=Nat.mul_le_mul_left (r^2) (Nat.mul_le_mul I J)
    dsimp[γ,gamma154]
    nlinarith only[H]
  have hCγ:C < γ:=by
    have I:2*r^4 < r^6:=by
      have J:2 < r^2:=by have H: (2:ℕ)^2 ≤ r^2:=Nat.pow_le_pow_left (by omega) _;norm_num at H;omega
      have H:=Nat.mul_lt_mul_of_pos_right J (pow_pos hr.pos 4)
      nlinarith only[H]
    exact ((sigmaCarrier_bound156 hR).2.trans I).trans_le hγ6
  have hTwo:∀ t∈S,2 ≤ t:=fun t ht=>(Nat.prime_of_mem_primeFactors ht).two_le
  obtain ⟨hMomPhi,hMomSig⟩:=squarefree_moments154 hm0 he
  have hProd:pProd174 S=m:=product156 hm0 he
  have hMP:pMinus174 S=m.totient:=hMomPhi.symm
  have hMS:pPlus174 S=σ 1 m:=hMomSig.symm
  have hPhiEq:A*pProd174 S=β*pMinus174 S+B:=by rw[hProd,hMP];exact hP
  have hSigmaEq:γ*pPlus174 S=D*pProd174 S+C:=by rw[hProd,hMS];exact hS
  have hRules:=prefix_rules174 S A β B D γ C hTwo hB hBβ (sigmaCarrier_bound156 hR).1 hCγ hPhiEq hSigmaEq
  have hBound:=finite_product174 A β B k hB hBβ S hTwo (by rfl) 1 1 (by decide) (by decide) le_rfl (by simpa using hPhiEq)
  have hmBound:m ≤ (β*k)^(2^k-1):=by simpa only[one_mul,one_pow,mul_one,hProd] using hBound
  have hScale:β*k ≤ r^4*K:=Nat.mul_le_mul hβ4 hK.le
  have hExpo:2^k-1 ≤ 2^K-1:=Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide:0 < (2:ℕ)) hK.le) _
  have hBase:0 < r^4*K:=Nat.mul_pos (pow_pos hr.pos _) (by dsimp[K];omega)
  have hmCap:m ≤ cap:=
    (hmBound.trans (Nat.pow_le_pow_left hScale _)).trans (Nat.pow_le_pow_right hBase hExpo)
  have hW6:W^2 < r^6:=by
    have H:=Nat.pow_lt_pow_left hW3 (by decide:2≠0)
    simpa only[←pow_mul,show 3*2=6 by decide] using H
  have huBound:u < r^6*cap:=by
    have I:=Nat.mul_lt_mul_of_pos_right hW6 (show 0 < m by omega)
    have J:=Nat.mul_le_mul_left (r^6) hmCap
    dsimp[W] at I
    rw[hU]
    nlinarith only[I,J]
  have hsBound:s ≤ r^4*cap:=by
    have hr2:6 < r^2:=by
      have H:(3:ℕ)^2 ≤ r^2:=Nat.pow_le_pow_left (by omega) _
      norm_num at H;omega
    have H:r^2*s < r^2*(r^4*cap+1):=by nlinarith only[huBound,hAB,hr2]
    have I:=Nat.lt_of_mul_lt_mul_left H
    omega
  exact ⟨B,hB,hBr,hBM,hK,hmBound,hmCap,huBound,hsBound,hRules⟩

/-- For an exact signed moment aP=bF+B, the reduced product residue
is computed by a single extended-gcd operation. No coprimality
assumption on the original coefficients is needed. -/
private def productResidue234 (a b:ℕ)(B:ℤ):ℕ :=
  ((Nat.gcdA a b*B)%(b:ℤ)).toNat/(a.gcd b)

theorem signed_moment_residue234 (a b P:ℕ)(F B:ℤ)(hb:0  <  b)
    (hEq:(a:ℤ)*P=(b:ℤ)*F+B):
    P%(b/(a.gcd b))=productResidue234 a b B := by
  let k:=a.gcd b
  let v:=b/k
  have hk:0  <  k:=Nat.gcd_pos_of_pos_right a hb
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
    (F G F' G':ℤ)(hb:0  <  b)(hg:0  <  g)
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

/-- The two reduced residues can be combined explicitly using one more
extended-gcd computation, even when their moduli are not coprime. -/
private def combineResidues235 (v w x y : ℕ) : ℕ :=
  x + v * productResidue234 v w ((y : ℤ) - x)

theorem combined_residue235 (v w P : ℕ) (hv : 0  <  v) (hw : 0  <  w) :
    P % (v.lcm w) = combineResidues235 v w (P % v) (P % w) := by
  let k := P/v
  let t := P/w
  let x := P%v
  let y := P%w
  let e := v.gcd w
  let W := w/e
  have hx : x  <  v := Nat.mod_lt _ hv
  have hX : P=x+v*k := (Nat.mod_add_div P v).symm
  have hY : P=y+w*t := (Nat.mod_add_div P w).symm
  have hXI : (P:ℤ)=(x:ℤ)+(v:ℤ)*k := by exact_mod_cast hX
  have hYI : (P:ℤ)=(y:ℤ)+(w:ℤ)*t := by exact_mod_cast hY
  have hEq : (v:ℤ)*k=(w:ℤ)*t+((y:ℤ)-x) := by linarith
  have hK := signed_moment_residue234 v w k t ((y:ℤ)-x) hw hEq
  change k%W=productResidue234 v w ((y:ℤ)-x) at hK
  have hW : 0  <  W := Nat.div_gcd_pos_of_pos_right v hw
  have hL : v.lcm w=v*W := by
    rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right v w)]
  have heq : P=x+v*(k%W)+(v*W)*(k/W) := by
    have H := Nat.mod_add_div k W
    calc
      P=x+v*k := hX
      _=x+v*(k%W+W*(k/W)) := congrArg (fun z=>x+v*z) H.symm
      _=_ := by ring
  have hlt : x+v*(k%W)  <  v*W := by
    have hh : k%W  <  W := Nat.mod_lt _ hW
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
    (hb : 0  <  b) (hg : 0  <  g) (hc : 0  <  C) (hU : U.Coprime b)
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

private theorem cubic_card_free235 (V W:Finset ℕ)(T:ℕ)
    (hT:0  <  T)(hV:∀ t∈V,T≤t)(hW:∀ t∈W,t≤T)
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
    (hr : 4096 ≤ r) (hp : r  <  p) (hq : p  <  q) (hm : m ≠ 0)
    (hB : B  <  r) (he : ∀ t∈m.primeFactors,m.factorization t=1)
    (hPhi : (r-1)*(p*q)*m=beta154 r p q*m.totient+B) :
    ∀ t∈m.primeFactors, r  <  t := by
  let S := m.primeFactors
  let W := p*q
  let F := pMinus174 S
  have hF : 0  <  F := by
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
  have hlt : (r-1)*m  <  r*F := by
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


private theorem prime_three164 {p:ℕ}(hp:p.Prime)(h:3  <  p):p%3≠0:=by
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
    (hr:r.Prime)(hp:p.Prime)(hq:q.Prime)(hR:4096 ≤ r)(hrp:r  <  p)(hpq:p  <  q)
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



private def crossCarrier238 (r:ℕ):ℕ := r^4+4*r^2+7*r+6

/-- The factor pq in the cross residual is extraneous to the joint
modulus. The remaining cross carrier is the fixed quartic. -/
theorem cross_factor238 (r p q B:ℕ)(hr:1  ≤  r)
    (hBM:B*(p*q)=carrier152 r):
    ((r^2+r+1)*(p*q)^2)*B+((r-1)*(p*q))*sigmaCarrier154 r=
      (p*q)*(2*r*crossCarrier238 r) := by
  have H:((r^2+r+1)*(p*q)^2)*B=(r^2+r+1)*(p*q)*carrier152 r:=by rw[←hBM];ring
  rw[H]
  unfold carrier152 sigmaCarrier154 crossCarrier238
  zify[hr]
  ring

private theorem close_carrier_bounds238 {r:ℕ}(hr:4096  ≤  r) :
    32*crossCarrier238 r  ≤  33*r^4 ∧ 32*sigmaCarrier154 r  ≤  33*r^4 := by
  have H1:=Nat.mul_le_mul_right r hr
  have H2:=Nat.mul_le_mul_right (r^2) hr
  have H3:=Nat.mul_le_mul_right (r^3) hr
  unfold crossCarrier238 sigmaCarrier154
  constructor <;> nlinarith only[H1,H2,H3,hr]

private theorem repeated_primes_coprime238 {r p q B b g a d P F G:ℕ}
    (hr:4096  ≤  r)(hp:p.Prime)(hq:q.Prime)(hrp:r   <   p)(hpq:p   <   q)
    (hB:0   <   B)(hBr:B   <   r)(hBM:B*(p*q)=carrier152 r)
    (ha:(p*q)∣a)(hd:(p*q)∣d)
    (hPhi:a*P=b*F+B)(hSig:g*G=d*P+sigmaCarrier154 r):
    (p*q).Coprime (b*g) := by
  have hPrime (t:ℕ)(ht:t.Prime)(hrt:r   <   t)(htW:t∣p*q):t.Coprime (b*g) := by
    have htb:¬t∣b:=by
      intro H
      have J:=Nat.dvd_sub (dvd_mul_of_dvd_left (htW.trans ha) P) (dvd_mul_of_dvd_left H F)
      rw[hPhi,Nat.add_sub_cancel_left] at J
      have K:=Nat.le_of_dvd hB J
      omega
    have htg:¬t∣g:=by
      intro H
      have J:=Nat.dvd_sub (dvd_mul_of_dvd_left H G) (dvd_mul_of_dvd_left (htW.trans hd) P)
      rw[hSig,Nat.add_sub_cancel_left] at J
      have hF:t∣carrier152 r:=by rw[←hBM];exact dvd_mul_of_dvd_right htW B
      have hC:=Nat.dvd_gcd hF J
      have K:=Nat.le_of_dvd (by decide:0   <   348) (hC.trans (carrier_sigma_gcd213 r (by omega)))
      omega
    exact (ht.coprime_iff_not_dvd.mpr htb).mul_right (ht.coprime_iff_not_dvd.mpr htg)
  exact (hPrime p hp hrp (dvd_mul_right _ _)).mul_left
    (hPrime q hq (by omega) (dvd_mul_left _ _))

/-- The product lower bound retains the near-unit totient ratio.
This is substantially sharper than the old factor-two estimate. -/
private theorem repeated_coefficients238 {r p q:ℕ}(hr:4096  ≤  r)(hrp:r   <   p)(hpq:p   <   q):
    31*r*(p*q)  ≤  32*beta154 r p q ∧ r^2*(p*q)^2  ≤  gamma154 r p q := by
  have J:64*p  ≤  p*q:=by
    have H:=Nat.mul_le_mul_left p (show 64  ≤  q by omega)
    nlinarith only[H]
  have K:64*q  ≤  p*q:=by exact Nat.mul_le_mul_right q (by omega)
  have L:31*(p*q)  ≤  32*((p-1)*(q-1)):=by
    zify[show 1  ≤  p by omega,show 1  ≤  q by omega] at J K ⊢
    nlinarith only[J,K]
  constructor
  · have H:=Nat.mul_le_mul_left r L
    unfold beta154
    nlinarith only[H]
  · have H:=Nat.mul_le_mul
      (show p^2  ≤  p^2+p+1 by omega) (show q^2  ≤  q^2+q+1 by omega)
    have J:=Nat.mul_le_mul_left (r^2) H
    unfold gamma154
    nlinarith only[J]


/-- The lower hyperbola forces the repeated-prime product to be
almost 4r², not merely r². Its cube is at least 63r⁶. -/
private theorem repeated_product238 {r p q : ℕ}
    (hr:4096 ≤ r) (hrp:r  <  p) (hpq:p  <  q)
    (hSlope:r*(p+q-1)  <  p*q) :
    63*r^6 ≤ (p*q)^3 := by
  let x:=p-r
  let y:=q-r
  have hx:p=r+x:=by dsimp[x];omega
  have hy:q=r+y:=by dsimp[y];omega
  have hxy:r^2  <  x*y+r:=by
    rw[hx,hy] at hSlope
    zify[show 1 ≤ r+x+(r+y) by omega] at hSlope
    zify
    nlinarith only[hSlope]
  have hSum:2*r ≤ x+y:=by
    by_contra! h
    have P:x+y ≤ 2*r-1:=by omega
    have Q:=Nat.pow_le_pow_left P 2
    have K:(4:ℤ)*x*y ≤ ((x:ℤ)+y)^2:=by
      nlinarith only[sq_nonneg ((x:ℤ)-(y:ℤ))]
    have L:4*r^2+4 ≤ 4*x*y+4*r:=by
      have I:=Nat.mul_le_mul_left 4 (show r^2+1 ≤ x*y+r by omega)
      nlinarith only[I]
    zify[show 1 ≤ 2*r by omega] at Q L
    nlinarith only[Q,L,K]
  have hW:p*q=r^2+r*(x+y)+x*y:=by rw[hx,hy];ring
  have I:=Nat.mul_le_mul_left r hSum
  have hWide:255*r^2 ≤ 64*(p*q):=by
    have J:64*r ≤ r^2:=by
      have K:=Nat.mul_le_mul_right r (show 64 ≤ r by omega)
      simpa[pow_two] using K
    nlinarith only[hW,I,hxy,J]
  have H:=Nat.pow_le_pow_left hWide 3
  have J:=Nat.mul_le_mul_right (r^6) (by decide:262144*63 ≤ 255^3)
  have L:262144*(63*r^6) ≤ 262144*(p*q)^3:=by nlinarith only[H,J]
  exact Nat.le_of_mul_le_mul_left L (by decide)

/-- Every subset has nearly the same predecessor product as its
ordinary product, not just the previously established factor two. -/
private theorem near_phi_prefix238 (S V:Finset ℕ)(r p q B:ℕ)
    (hr:4096  ≤  r)(hrp:r   <   p)(hpq:p   <   q)(hBr:B   <   r)
    (h:∀ t∈S,2  ≤  t)(hV:V⊆S)
    (hPhi:(r-1)*(p*q)*pProd174 S=beta154 r p q*pMinus174 S+B):
    31*pProd174 V  ≤  32*pMinus174 V := by
  let W:=S\V
  let U:=pProd174 V
  let P:=pProd174 W
  let F:=pMinus174 S
  have hUnion:V∪W=S:=Finset.union_sdiff_of_subset hV
  have hDis:Disjoint V W:=Finset.disjoint_sdiff
  obtain ⟨hU,hFV,hGV,hFP,hPG⟩:=prod_pos174 V (fun t ht=>h t (hV ht))
  obtain ⟨hP,hFW,hGW,hFWP,hPWG⟩:=prod_pos174 W (fun t ht=>h t (Finset.mem_sdiff.mp ht).1)
  have hProd:pProd174 S=U*P:=by rw[←hUnion];exact Finset.prod_union hDis
  have hMinus:pMinus174 S=pMinus174 V*pMinus174 W:=by rw[←hUnion];exact Finset.prod_union hDis
  have hBeta:beta154 r p q+r  ≤  r*(p*q):=by
    have E:beta154 r p q+r*(p+q-1)=r*(p*q):=by
      unfold beta154
      zify[show 1  ≤  p by omega,show 1  ≤  q by omega,show 1  ≤  p+q by omega]
      ring
    have J:=Nat.mul_le_mul_left r (show 1  ≤  p+q-1 by omega)
    simp only[mul_one] at J
    omega
  have hF:1  ≤  F:=by
    dsimp[F]
    rw[hMinus]
    exact Nat.mul_pos hFV hFW
  have hFull:(r-1)*pProd174 S   <   r*F:=by
    by_contra! hBad
    have J:=Nat.mul_le_mul_left (p*q) hBad
    have K:=Nat.mul_le_mul_right F hBeta
    have I:=Nat.mul_le_mul_left r hF
    change (r-1)*(p*q)*pProd174 S=beta154 r p q*F+B at hPhi
    nlinarith only[J,K,I,hPhi,hBr]
  change (r-1)*pProd174 S   <   r*pMinus174 S at hFull
  rw[hProd,hMinus] at hFull
  have K:=Nat.mul_le_mul_left (r*pMinus174 V) hFWP
  have I:((r-1)*U)*P  ≤  (r*pMinus174 V)*P:=by
    change pMinus174 W  ≤  P at hFWP
    change (r*pMinus174 V)*pMinus174 W  ≤  (r*pMinus174 V)*P at K
    nlinarith only[hFull,K]
  have H: (r-1)*U  ≤  r*pMinus174 V:=Nat.le_of_mul_le_mul_right I hP
  have L:=Nat.mul_le_mul_right U (show 31*r  ≤  32*(r-1) by omega)
  have J:=Nat.mul_le_mul_left 32 H
  have E:r*(31*U)  ≤  r*(32*pMinus174 V):=by nlinarith only[L,J]
  exact Nat.le_of_mul_le_mul_left E (by omega)

/-- Extra divisors of C which are coprime to the selected product
are genuinely absent from gcd(U,C), and hence strengthen recovery. -/
private theorem carrier_divisor238 (U C d:ℕ)(hD:d∣C)(hCo:d.Coprime U):
    d*U.gcd C∣C := by
  obtain ⟨y,hy⟩:=Nat.gcd_dvd_right U C
  have hC:d.Coprime (U.gcd C):=hCo.of_dvd_right (Nat.gcd_dvd_left U C)
  rw[hy] at hD
  have Y:d∣y:=hC.dvd_of_dvd_mul_left hD
  obtain ⟨z,hz⟩:=Y
  refine ⟨z,?_⟩
  calc
    C=U.gcd C*y:=hy
    _=d*U.gcd C*z:=by rw[hz];ring


/-- The maximal divisor of the fixed carrier coprime to a selected
product is explicitly obtained by retaining the full prime powers
whose bases do not divide that product. -/
private def freeCarrier238 (U C:ℕ):ℕ :=
  ∏ t∈C.primeFactors.filter (fun t=>¬t∣U),t^C.factorization t

theorem freeCarrier_max238 (U C:ℕ)(hC:C≠0) :
    freeCarrier238 U C∣C ∧ (freeCarrier238 U C).Coprime U ∧
      ∀ E:ℕ,E∣C → E.Coprime U → E∣freeCarrier238 U C := by
  let V:=C.primeFactors.filter (fun t=>¬t∣U)
  have hsub:V⊆C.primeFactors:=Finset.filter_subset _ _
  have E:=Nat.prod_factorization_pow_eq_self hC
  rw[Nat.prod_factorization_eq_prod_primeFactors] at E
  constructor
  · have hD:freeCarrier238 U C∣∏ t∈C.primeFactors,t^C.factorization t:=
      Finset.prod_dvd_prod_of_subset V C.primeFactors (fun t:ℕ=>t^C.factorization t) hsub
    exact hD.trans (dvd_of_eq E)
  constructor
  · apply Nat.coprime_prod_left_iff.mpr
    intro t ht
    obtain ⟨htC,htU⟩:=Finset.mem_filter.mp ht
    exact ((Nat.prime_of_mem_primeFactors htC).coprime_iff_not_dvd.mpr htU).pow_left _
  · intro E hEC hCo
    have hE:E≠0:=by
      intro h
      rw[h,zero_dvd_iff] at hEC
      exact hC hEC
    have hS:E.primeFactors⊆V:=by
      intro t ht
      have tp:=Nat.prime_of_mem_primeFactors ht
      have htd:=Nat.dvd_of_mem_primeFactors ht
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨tp,htd.trans hEC,hC⟩,
          tp.coprime_iff_not_dvd.mp (hCo.of_dvd_left htd)⟩
    have hPow (t:ℕ)(ht:t∈E.primeFactors):t^E.factorization t∣t^C.factorization t:=
      pow_dvd_pow t ((Nat.factorization_le_iff_dvd hE hC).mpr hEC t)
    have hEprod:=Nat.prod_factorization_pow_eq_self hE
    rw[Nat.prod_factorization_eq_prod_primeFactors] at hEprod
    rw[←hEprod]
    unfold freeCarrier238
    exact (Finset.prod_dvd_prod_of_dvd _ _ hPow).trans
      (Finset.prod_dvd_prod_of_subset E.primeFactors V (fun t:ℕ=>t^C.factorization t) hS)

/-- Unconditional recovery from the largest third of the prime
support. The pq cancellation and ternary carrier divisor improve
the exact joint CRT modulus beyond the square of the selected
product, including all selected primes dividing the sigma carrier.
Any other carrier divisor coprime to that product improves the
explicit scaled recovery inequality as well. -/
private def ThirdRecovery238 (S:Finset ℕ)(r p q B:ℕ):Prop :=
  r%3=2 ∧
  ∀ V:Finset ℕ,V⊆S →
    let U:=pProd174 V
    let P:=pProd174 (S\V)
    let W:=p*q
    let H:=crossCarrier238 r
    let C:=sigmaCarrier154 r
    let a:=(r-1)*W*U
    let b:=beta154 r p q*pMinus174 V
    let d:=(r^2+r+1)*W^2*U
    let g:=gamma154 r p q*pPlus174 V
    let v:=b/(a.gcd b)
    let w:=g/(d.gcd g)
    let L:=v.lcm w
    let z:=combineResidues235 v w (productResidue234 a b B) (productResidue234 d g (-(C:ℤ)))
    W.Coprime (b*g) ∧ U.Coprime b ∧ b*g∣(U.gcd C)*(2*r*H)*L ∧
    961*r^2*W^3*U^2  ≤  2048*(U.gcd C)*H*L ∧
    181629*U^2 ≤ 2178*L ∧ 83*U^2  <  L ∧ P%L=z ∧
    freeCarrier238 U C∣C ∧ (freeCarrier238 U C).Coprime U ∧
    (∀ E:ℕ,E∣C → E.Coprime U → E∣freeCarrier238 U C) ∧
    (P≤83*U^2 → P < L ∧ P=z) ∧
    (∀ E:ℕ,E∣C → E.Coprime U →
      E*U.gcd C∣C ∧ 961*r^2*W^3*U^2*E  ≤  2048*H*C*L ∧
      (2048*H*C*P < 961*r^2*W^3*U^2*E → P<L ∧ P=z) ∧
      ∀ T j:ℕ,0 < T → (∀ t∈V,T≤t) → (∀ t∈S\V,t≤T) →
        (S\V).card≤2*V.card+j → 2048*H*C*T^j < 961*r^2*W^3*E → P<L ∧ P=z) ∧
    ∀ T:ℕ,0   <   T → (∀ t∈V,T ≤ t) → (∀ t∈S\V,t ≤ T) →
      (S\V).card ≤ 2*V.card → P  <  L ∧ P=z

theorem third_recovery238 {m r p q B:ℕ}
    (hr:r.Prime)(hp:p.Prime)(hq:q.Prime)(hrp:r   <   p)(hpq:p   <   q)
    (hR:4096  ≤  r)(hm:m≠0)(he:∀ t∈m.primeFactors,m.factorization t=1)
    (hk:3  ≤  m.primeFactors.card)(hB:0   <   B)(hBr:B   <   r)
    (hBM:B*(p*q)=carrier152 r)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hSig:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    ThirdRecovery238 m.primeFactors r p q B := by
  let S:=m.primeFactors
  let W0:=p*q
  let H:=crossCarrier238 r
  let C:=sigmaCarrier154 r
  let A:=(r-1)*W0
  let D:=(r^2+r+1)*W0^2
  let β:=beta154 r p q
  let γ:=gamma154 r p q
  have hAbove:=cofactor_above213 hR hrp hpq hm hBr he hPhi
  have hNot3:¬3∣m:=by
    intro hd
    have J:3∈m.primeFactors:=Nat.mem_primeFactors.mpr ⟨Nat.prime_three,hd,hm⟩
    have I:=hAbove 3 J
    omega
  obtain ⟨hPr,hQr,hT,hNon⟩:=cofactor_three_residues178 (B:=B) hr hp hq hR hrp hpq hm he hNot3 hSig
  obtain ⟨hM3,_,hPhi3⟩:=cofactor_mod_three164 hm he hT
  have hPhi9:9∣m.totient:=by
    have I:(3:ℕ)^2∣3^m.primeFactors.card:=pow_dvd_pow 3 (by omega)
    exact I.trans hPhi3
  have hR3:=r_three164 hr.one_le (prime_three164 hr (by omega)) hPr hQr hM3 hPhi9 hBM hPhi
  have hC3:3∣C:=by
    have R:(r:ZMod 3)=2:=(ZMod.natCast_eq_natCast_iff' r 2 3).mpr hR3
    apply (ZMod.natCast_eq_zero_iff C 3).mp
    unfold C sigmaCarrier154
    push_cast
    rw[R]
    decide
  have hC:0   <   C:=(sigmaCarrier_bound156 hR).1
  have hH:0   <   H:=by unfold H crossCarrier238;omega
  obtain ⟨hHcap,hCcap⟩:=close_carrier_bounds238 hR
  obtain ⟨hBcoef,hGcoef⟩:=repeated_coefficients238 hR hrp hpq
  have hW0:0   <   W0:=Nat.mul_pos hp.pos hq.pos
  have hm1:1  <  m:=by have J:=cofactor_size158 hm he hk;omega
  have hBeta:r ≤ β:=by
    have I:1 ≤ (p-1)*(q-1):=Nat.mul_pos (by omega) (by omega)
    have J:=Nat.mul_le_mul_left r I
    dsimp[β,beta154]
    nlinarith only[J]
  have hAp:A  <  β:=by
    have hT:=Nat.totient_lt m hm1
    have I:=Nat.mul_le_mul_left β (show m.totient+1 ≤ m by omega)
    have E:A*m=β*m.totient+B:=hPhi
    have J:A*m  <  β*m:=by nlinarith only[I,E,hBeta,hBr]
    exact Nat.lt_of_mul_lt_mul_right J
  have hBetaId:β+r*(p+q-1)=r*W0:=by
    dsimp[β,beta154,W0]
    zify[hp.one_le,hq.one_le,show 1 ≤ p+q by omega]
    ring
  have hAid:A+W0=r*W0:=by dsimp[A];zify[hr.one_le];ring
  have hSlope:r*(p+q-1)  <  p*q:=by change r*(p+q-1) < W0;omega
  have hW63:63*r^6≤W0^3:=repeated_product238 hR hrp hpq hSlope
  have hW2:r^2  ≤  W0:=by
    dsimp[W0]
    rw[pow_two]
    exact Nat.mul_le_mul hrp.le (by omega)
  have hp0:0  <  β:=Nat.mul_pos (Nat.mul_pos hr.pos (by omega)) (by omega)
  have hg0:0   <   γ:=Nat.mul_pos (pow_pos hr.pos _) (Nat.mul_pos (by positivity) (by positivity))
  obtain ⟨hMP,hMS⟩:=squarefree_moments154 hm he
  have hProdS:pProd174 S=m:=product156 hm he
  have hMP':pMinus174 S=m.totient:=hMP.symm
  have hMS':pPlus174 S=σ 1 m:=hMS.symm
  have hPhiS:A*pProd174 S=β*pMinus174 S+B:=by rw[hProdS,hMP'];exact hPhi
  have hSigS:γ*pPlus174 S=D*pProd174 S+C:=by rw[hProdS,hMS'];exact hSig
  refine ⟨hR3,?_⟩
  intro V hV
  let W:=S\V
  let U:=pProd174 V
  let P:=pProd174 W
  let a:=A*U
  let b:=β*pMinus174 V
  let d:=D*U
  let g:=γ*pPlus174 V
  let v:=b/(a.gcd b)
  let w:=g/(d.gcd g)
  let L:=v.lcm w
  let G:=U.gcd C
  let z:=combineResidues235 v w (productResidue234 a b B) (productResidue234 d g (-(C:ℤ)))
  have hUnion:V∪W=S:=Finset.union_sdiff_of_subset hV
  have hDis:Disjoint V W:=Finset.disjoint_sdiff
  have hS2:∀ t∈S,2 ≤ t:=fun t ht=>(Nat.prime_of_mem_primeFactors ht).two_le
  obtain ⟨hU,hFV,hGV,hFP,hPG⟩:=prod_pos174 V (fun t ht=>hS2 t (hV ht))
  obtain ⟨hP,hFW,hGW,hFWP,hPWG⟩:=prod_pos174 W (fun t ht=>hS2 t (Finset.mem_sdiff.mp ht).1)
  have hProd:pProd174 S=U*P:=by rw[←hUnion];exact Finset.prod_union hDis
  have hMinus:pMinus174 S=pMinus174 V*pMinus174 W:=by rw[←hUnion];exact Finset.prod_union hDis
  have hPlus:pPlus174 S=pPlus174 V*pPlus174 W:=by rw[←hUnion];exact Finset.prod_union hDis
  have hPhiW:a*P=b*pMinus174 W+B:=by rw[hProd,hMinus] at hPhiS;dsimp[a,b];nlinarith only[hPhiS]
  have hSigW:g*pPlus174 W=d*P+C:=by rw[hProd,hPlus] at hSigS;dsimp[d,g];nlinarith only[hSigS]
  have hb:0  <  b:=Nat.mul_pos hp0 hFV
  have hg:0  <  g:=Nat.mul_pos hg0 hGV
  have hv:0   <   v:=Nat.div_gcd_pos_of_pos_right a hb
  have hw:0   <   w:=Nat.div_gcd_pos_of_pos_right d hg
  have hL:0   <   L:=Nat.lcm_pos hv hw
  have hG:0   <   G:=Nat.gcd_pos_of_pos_right U hC
  have haW:W0∣a:=by dsimp[a,A]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hdW:W0∣d:=by
    dsimp[d,D]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide:2≠0)) _) _
  have hWCop:W0.Coprime (b*g):=
    repeated_primes_coprime238 hR hp hq hrp hpq hB hBr hBM haW hdW hPhiW hSigW
  have hUb : U.Coprime b := by
    apply Nat.coprime_prod_left_iff.mpr
    intro t ht
    have htp:t.Prime:=Nat.prime_of_mem_primeFactors (hV ht)
    apply htp.coprime_iff_not_dvd.mpr
    intro htb
    have htU:t∣U:=Finset.dvd_prod_of_mem (fun t:ℕ=>t) ht
    have hta:t∣a:=dvd_mul_of_dvd_right htU A
    have J:=Nat.dvd_sub (dvd_mul_of_dvd_left hta P) (dvd_mul_of_dvd_left htb (pMinus174 W))
    rw[hPhiW,Nat.add_sub_cancel_left] at J
    have K:=Nat.le_of_dvd hB J
    have I:=hAbove t (hV ht)
    omega
  have hDvd0: b*g∣G*(D*B+A*C)*L :=
    (joint_content235 A D U b g B C P (pMinus174 W) (pPlus174 W)
      hb hg hC hUb hPhiW hSigW).2.2
  have hE:D*B+A*C=W0*(2*r*H):=cross_factor238 r p q B hr.one_le hBM
  rw[hE,show G*(W0*(2*r*H))*L=W0*(G*(2*r*H)*L) by ring] at hDvd0
  have hDvd:b*g∣G*(2*r*H)*L:=hWCop.symm.dvd_of_dvd_mul_left hDvd0
  have hCross:b*g ≤ G*(2*r*H)*L:=Nat.le_of_dvd (by positivity) hDvd
  have hNear:31*U ≤ 32*pMinus174 V:=near_phi_prefix238 S V r p q B hR hrp hpq hBr hS2 hV hPhiS
  have hBg:961*r^3*W0^3*U^2 ≤ 1024*(b*g):=by
    change 31*r*W0 ≤ 32*β at hBcoef
    change r^2*W0^2 ≤ γ at hGcoef
    have I:=Nat.mul_le_mul (Nat.mul_le_mul hBcoef hGcoef) (Nat.mul_le_mul hNear hPG)
    dsimp[b,g]
    nlinarith only[I]
  have hScaled:961*r^2*W0^3*U^2 ≤ 2048*G*H*L:=by
    have J:=Nat.mul_le_mul_left 1024 hCross
    have I:r*(961*r^2*W0^3*U^2) ≤ r*(2048*G*H*L):=by nlinarith only[hBg,J]
    exact Nat.le_of_mul_le_mul_left I hr.pos
  have h3U:(3:ℕ).Coprime U:=by
    apply Nat.coprime_prod_right_iff.mpr
    intro t ht
    have htP:=Nat.prime_of_mem_primeFactors (hV ht)
    have hct:t.Coprime 3:=htP.coprime_iff_not_dvd.mpr (fun H=>by
      have K:=Nat.le_of_dvd (by decide:0  <  3) H
      have I:=hAbove t (hV ht)
      omega)
    exact hct.symm
  have h3G:3*G∣C:=carrier_divisor238 U C 3 hC3 h3U
  have h3GC:3*G ≤ C:=Nat.le_of_dvd hC h3G
  change 32*H ≤ 33*r^4 at hHcap
  change 32*C ≤ 33*r^4 at hCcap
  have hGcap:96*G ≤ 33*r^4:=by
    have I:=Nat.mul_le_mul_left 32 h3GC
    nlinarith only[I,hCcap]
  have hGH:3072*G*H ≤ 1089*r^8:=by
    have I:=Nat.mul_le_mul hGcap hHcap
    nlinarith only[I]
  have hRatio:181629*U^2 ≤ 2178*L:=by
    have I:=Nat.mul_le_mul_left 3 hScaled
    have J:=Nat.mul_le_mul_right (2*L) hGH
    have K:=Nat.mul_le_mul_left (2883*r^2*U^2) hW63
    have E:r^8*(181629*U^2)≤r^8*(2178*L):=by nlinarith only[I,J,K]
    exact Nat.le_of_mul_le_mul_left E (by positivity)
  have hBigger:83*U^2  <  L:=by
    have I:0  <  U^2:=by positivity
    omega
  have hpI:(a:ℤ)*P=(b:ℤ)*pMinus174 W+B:=by exact_mod_cast hPhiW
  have hsI':(g:ℤ)*pPlus174 W=(d:ℤ)*P+C:=by exact_mod_cast hSigW
  have hsI:(d:ℤ)*P=(g:ℤ)*pPlus174 W+(-(C:ℤ)):=by linarith
  have Rp:=signed_moment_residue234 a b P (pMinus174 W) B hb hpI
  have Rs:=signed_moment_residue234 d g P (pPlus174 W) (-(C:ℤ)) hg hsI
  have hRes:P%L=z:=by
    have J:=combined_residue235 v w P hv hw
    change P%v=productResidue234 a b B at Rp
    change P%w=productResidue234 d g (-(C:ℤ)) at Rs
    rw[Rp,Rs] at J
    exact J
  have hRec (hLt:P   <   L):P  <  L ∧ P=z:=⟨hLt,by rwa[Nat.mod_eq_of_lt hLt] at hRes⟩
  have hURec (hPU:P≤83*U^2):P  <  L ∧ P=z:=hRec (hPU.trans_lt hBigger)
  change W0.Coprime (b*g) ∧ U.Coprime b ∧ b*g∣G*(2*r*H)*L ∧
    961*r^2*W0^3*U^2 ≤ 2048*G*H*L ∧ 181629*U^2 ≤ 2178*L ∧ 83*U^2  <  L ∧ P%L=z ∧ _
  obtain ⟨hFreeD,hFreeCo,hFreeMax⟩:=freeCarrier_max238 U C hC.ne'
  refine ⟨hWCop,hUb,hDvd,hScaled,hRatio,hBigger,hRes,hFreeD,hFreeCo,hFreeMax,hURec,?_,?_⟩
  · intro E hE hCo
    have hEG:E*G∣C:=carrier_divisor238 U C E hE hCo
    have hEGC:E*G ≤ C:=Nat.le_of_dvd hC hEG
    have I:=Nat.mul_le_mul_right E hScaled
    have J:=Nat.mul_le_mul_right (2048*H*L) hEGC
    have hBound:961*r^2*W0^3*U^2*E ≤ 2048*H*C*L:=by nlinarith only[I,J]
    refine ⟨hEG,hBound,?_,?_⟩
    · intro hSmall
      apply hRec
      exact Nat.lt_of_mul_lt_mul_left (hSmall.trans_le hBound)
    · intro T j hT hTop hBot hCard hBudget
      have hUp:T^V.card≤U:=by
        calc
          _=∏ _t∈V,T:=by simp
          _≤U:=by dsimp[U,pProd174];exact Finset.prod_le_prod' hTop
      have hPp:P≤T^W.card:=by
        calc
          _≤∏ _t∈W,T:=by dsimp[P,pProd174];exact Finset.prod_le_prod' hBot
          _=_:=by simp
      have hUp2:T^(2*V.card)≤U^2:=by
        rw[mul_comm 2 V.card,pow_mul]
        exact Nat.pow_le_pow_left hUp _
      have hCap:P≤T^j*U^2:=by
        calc
          P≤T^W.card:=hPp
          _≤T^(2*V.card+j):=Nat.pow_le_pow_right hT hCard
          _=T^j*T^(2*V.card):=by rw[pow_add,mul_comm]
          _≤T^j*U^2:=Nat.mul_le_mul_left _ hUp2
      have I:=Nat.mul_le_mul_left (2048*H*C) hCap
      change 2048*H*C*T^j < 961*r^2*W0^3*E at hBudget
      have J:=Nat.mul_lt_mul_of_pos_right hBudget (show 0 < U^2 by positivity)
      have hSmall:2048*H*C*P < 961*r^2*W0^3*U^2*E:=by nlinarith only[I,J]
      exact hRec (Nat.lt_of_mul_lt_mul_left (hSmall.trans_le hBound))
  · intro T hT hTop hBot hCard
    exact hURec ((cubic_card_free235 V W T hT hTop hBot hCard).trans (by have I:=Nat.mul_le_mul_right (U^2) (show 1≤83 by decide);simpa using I))



/-- Counts of the two odd residue classes give stronger exact moment
divisors: every omitted prime is 1 mod 3, and one of t-1,t+1 is
a multiple of four. Their combined mandatory multiplier is 24 per prime. -/
private theorem class_moment_divisors239 (W:Finset ℕ)
    (hT:∀ t∈W,t%3=1)(hOdd:∀ t∈W,t%2=1):
    ∃ h l:ℕ,h+l=W.card ∧
      12^h*6^l∣pMinus174 W ∧ 2^h*4^l∣pPlus174 W ∧
      (pProd174 W:ZMod 12)=(7:ZMod 12)^l := by
  induction W using Finset.induction_on with
  | empty => exact ⟨0,0,by simp[pMinus174,pPlus174,pProd174]⟩
  | @insert t W ht ih =>
    obtain ⟨h,l,hCard,hD,hG,hProd⟩:=ih
      (fun x hx=>hT x (Finset.mem_insert_of_mem hx))
      (fun x hx=>hOdd x (Finset.mem_insert_of_mem hx))
    have ht3:=hT t (Finset.mem_insert_self _ _)
    have ht2:=hOdd t (Finset.mem_insert_self _ _)
    have hcard: (insert t W).card=W.card+1:=Finset.card_insert_of_notMem ht
    have hMinus:pMinus174 (insert t W)=(t-1)*pMinus174 W:=Finset.prod_insert ht
    have hPlus:pPlus174 (insert t W)=(t+1)*pPlus174 W:=Finset.prod_insert ht
    have hProdIns:pProd174 (insert t W)=t*pProd174 W:=Finset.prod_insert ht
    by_cases h4:t%4=1
    · have hM:12∣t-1:=by omega
      have hP:2∣t+1:=by omega
      refine ⟨h+1,l,by omega,?_,?_,?_⟩
      rw[hMinus, pow_succ,show 12^h*12*6^l=12*(12^h*6^l) by ring]
      exact mul_dvd_mul hM hD
      rw[hPlus, pow_succ,show 2^h*2*4^l=2*(2^h*4^l) by ring]
      exact mul_dvd_mul hP hG
      have ht12:(t:ZMod 12)=1:=(ZMod.natCast_eq_natCast_iff' t 1 12).mpr (by omega)
      rw[hProdIns,Nat.cast_mul,ht12,hProd,one_mul]
    · have hM:6∣t-1:=by omega
      have hP:4∣t+1:=by omega
      refine ⟨h,l+1,by omega,?_,?_,?_⟩
      rw[hMinus, pow_succ,show 12^h*(6^l*6)=6*(12^h*6^l) by ring]
      exact mul_dvd_mul hM hD
      rw[hPlus, pow_succ,show 2^h*(4^l*4)=4*(2^h*4^l) by ring]
      exact mul_dvd_mul hP hG
      have ht12:(t:ZMod 12)=7:=(ZMod.natCast_eq_natCast_iff' t 7 12).mpr (by omega)
      rw[hProdIns,Nat.cast_mul,ht12,hProd,pow_succ,mul_comm]

private theorem class_multiplier239 (h l:ℕ):
    (12^h*6^l)*(2^h*4^l)=24^(h+l) := by
  calc
    _=(12^h*2^h)*(6^l*4^l):=by ring
    _=24^h*24^l:=by rw[←mul_pow,←mul_pow];norm_num
    _=_:=by rw[pow_add]

private def ClassRecovery239 (S:Finset ℕ)(r p q B:ℕ):Prop :=
  r%3=2 ∧
  ∀ V:Finset ℕ,V⊆S →
    let U:=pProd174 V
    let P:=pProd174 (S\V)
    let W:=p*q
    let H:=crossCarrier238 r
    let C:=sigmaCarrier154 r
    ∃ h l:ℕ,h+l=(S\V).card ∧
    let a:=(r-1)*W*U
    let b:=beta154 r p q*pMinus174 V*(12^h*6^l)
    let d:=(r^2+r+1)*W^2*U
    let g:=gamma154 r p q*pPlus174 V*(2^h*4^l)
    let v:=b/(a.gcd b)
    let w:=g/(d.gcd g)
    let L:=v.lcm w
    let z:=combineResidues235 v w (productResidue234 a b B) (productResidue234 d g (-(C:ℤ)))
    (12^h*6^l∣pMinus174 (S\V)) ∧ (2^h*4^l∣pPlus174 (S\V)) ∧
    (P:ZMod 12)=(7:ZMod 12)^l ∧ W.Coprime (b*g) ∧ U.Coprime b ∧ b*g∣(U.gcd C)*(2*r*H)*L ∧
    961*r^2*W^3*U^2*24^(h+l)  ≤  2048*(U.gcd C)*H*L ∧
    181629*U^2*24^(h+l) ≤ 2178*L ∧ 83*U^2*24^(h+l)  <  L ∧ P%L=z ∧
    freeCarrier238 U C∣C ∧ (freeCarrier238 U C).Coprime U ∧
    (∀ E:ℕ,E∣C → E.Coprime U → E∣freeCarrier238 U C) ∧
    (P≤83*U^2*24^(h+l) → P < L ∧ P=z) ∧
    (∀ E:ℕ,E∣C → E.Coprime U →
      E*U.gcd C∣C ∧ 961*r^2*W^3*U^2*24^(h+l)*E  ≤  2048*H*C*L ∧
      (2048*H*C*P < 961*r^2*W^3*U^2*24^(h+l)*E → P<L ∧ P=z) ∧
      ∀ T j:ℕ,0 < T → (∀ t∈V,T≤t) → (∀ t∈S\V,t≤T) →
        (S\V).card≤2*V.card+j → 2048*H*C*T^j < 961*r^2*W^3*24^(h+l)*E → P<L ∧ P=z) ∧
    ∀ T:ℕ,0   <   T → (∀ t∈V,T ≤ t) → (∀ t∈S\V,t ≤ T) →
      (S\V).card ≤ 2*V.card → P  <  L ∧ P=z

theorem class_recovery239 {m r p q B:ℕ}
    (hr:r.Prime)(hp:p.Prime)(hq:q.Prime)(hrp:r   <   p)(hpq:p   <   q)
    (hR:4096  ≤  r)(hm:m≠0)(he:∀ t∈m.primeFactors,m.factorization t=1)
    (hk:3  ≤  m.primeFactors.card)(hB:0   <   B)(hBr:B   <   r)
    (hBM:B*(p*q)=carrier152 r)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hSig:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    ClassRecovery239 m.primeFactors r p q B := by
  let S:=m.primeFactors
  let W0:=p*q
  let H:=crossCarrier238 r
  let C:=sigmaCarrier154 r
  let A:=(r-1)*W0
  let D:=(r^2+r+1)*W0^2
  let β:=beta154 r p q
  let γ:=gamma154 r p q
  have hAbove:=cofactor_above213 hR hrp hpq hm hBr he hPhi
  have hNot3:¬3∣m:=by
    intro hd
    have J:3∈m.primeFactors:=Nat.mem_primeFactors.mpr ⟨Nat.prime_three,hd,hm⟩
    have I:=hAbove 3 J
    omega
  obtain ⟨hPr,hQr,hT,hNon⟩:=cofactor_three_residues178 (B:=B) hr hp hq hR hrp hpq hm he hNot3 hSig
  obtain ⟨hM3,_,hPhi3⟩:=cofactor_mod_three164 hm he hT
  have hPhi9:9∣m.totient:=by
    have I:(3:ℕ)^2∣3^m.primeFactors.card:=pow_dvd_pow 3 (by omega)
    exact I.trans hPhi3
  have hR3:=r_three164 hr.one_le (prime_three164 hr (by omega)) hPr hQr hM3 hPhi9 hBM hPhi
  have hC3:3∣C:=by
    have R:(r:ZMod 3)=2:=(ZMod.natCast_eq_natCast_iff' r 2 3).mpr hR3
    apply (ZMod.natCast_eq_zero_iff C 3).mp
    unfold C sigmaCarrier154
    push_cast
    rw[R]
    decide
  have hC:0   <   C:=(sigmaCarrier_bound156 hR).1
  have hH:0   <   H:=by unfold H crossCarrier238;omega
  obtain ⟨hHcap,hCcap⟩:=close_carrier_bounds238 hR
  obtain ⟨hBcoef,hGcoef⟩:=repeated_coefficients238 hR hrp hpq
  have hW0:0   <   W0:=Nat.mul_pos hp.pos hq.pos
  have hm1:1  <  m:=by have J:=cofactor_size158 hm he hk;omega
  have hBeta:r ≤ β:=by
    have I:1 ≤ (p-1)*(q-1):=Nat.mul_pos (by omega) (by omega)
    have J:=Nat.mul_le_mul_left r I
    dsimp[β,beta154]
    nlinarith only[J]
  have hAp:A  <  β:=by
    have hT:=Nat.totient_lt m hm1
    have I:=Nat.mul_le_mul_left β (show m.totient+1 ≤ m by omega)
    have E:A*m=β*m.totient+B:=hPhi
    have J:A*m  <  β*m:=by nlinarith only[I,E,hBeta,hBr]
    exact Nat.lt_of_mul_lt_mul_right J
  have hBetaId:β+r*(p+q-1)=r*W0:=by
    dsimp[β,beta154,W0]
    zify[hp.one_le,hq.one_le,show 1 ≤ p+q by omega]
    ring
  have hAid:A+W0=r*W0:=by dsimp[A];zify[hr.one_le];ring
  have hSlope:r*(p+q-1)  <  p*q:=by change r*(p+q-1) < W0;omega
  have hW63:63*r^6≤W0^3:=repeated_product238 hR hrp hpq hSlope
  have hW2:r^2  ≤  W0:=by
    dsimp[W0]
    rw[pow_two]
    exact Nat.mul_le_mul hrp.le (by omega)
  have hp0:0  <  β:=Nat.mul_pos (Nat.mul_pos hr.pos (by omega)) (by omega)
  have hg0:0   <   γ:=Nat.mul_pos (pow_pos hr.pos _) (Nat.mul_pos (by positivity) (by positivity))
  obtain ⟨hMP,hMS⟩:=squarefree_moments154 hm he
  have hProdS:pProd174 S=m:=product156 hm he
  have hMP':pMinus174 S=m.totient:=hMP.symm
  have hMS':pPlus174 S=σ 1 m:=hMS.symm
  have hPhiS:A*pProd174 S=β*pMinus174 S+B:=by rw[hProdS,hMP'];exact hPhi
  have hSigS:γ*pPlus174 S=D*pProd174 S+C:=by rw[hProdS,hMS'];exact hSig
  refine ⟨hR3,?_⟩
  intro V hV
  let W:=S\V
  have hWT:∀ t∈W,t%3=1:=fun t ht=>hT t (Finset.mem_sdiff.mp ht).1
  have hWO (t:ℕ)(ht:t∈W):t%2=1:=by
    have hS':t∈S:=(Finset.mem_sdiff.mp ht).1
    have htP:=Nat.prime_of_mem_primeFactors hS'
    have hAbove':=hAbove t hS'
    exact htP.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨h,l,hCard,hFD,hGD,hProdClass⟩:=class_moment_divisors239 W hWT hWO
  refine ⟨h,l,hCard,?_⟩
  obtain ⟨F,hF⟩:=hFD
  obtain ⟨G0,hG0⟩:=hGD
  let U:=pProd174 V
  let P:=pProd174 W
  let a:=A*U
  let b:=β*pMinus174 V*(12^h*6^l)
  let d:=D*U
  let g:=γ*pPlus174 V*(2^h*4^l)
  let v:=b/(a.gcd b)
  let w:=g/(d.gcd g)
  let L:=v.lcm w
  let G:=U.gcd C
  let z:=combineResidues235 v w (productResidue234 a b B) (productResidue234 d g (-(C:ℤ)))
  have hUnion:V∪W=S:=Finset.union_sdiff_of_subset hV
  have hDis:Disjoint V W:=Finset.disjoint_sdiff
  have hS2:∀ t∈S,2 ≤ t:=fun t ht=>(Nat.prime_of_mem_primeFactors ht).two_le
  obtain ⟨hU,hFV,hGV,hFP,hPG⟩:=prod_pos174 V (fun t ht=>hS2 t (hV ht))
  obtain ⟨hP,hFW,hGW,hFWP,hPWG⟩:=prod_pos174 W (fun t ht=>hS2 t (Finset.mem_sdiff.mp ht).1)
  have hProd:pProd174 S=U*P:=by rw[←hUnion];exact Finset.prod_union hDis
  have hMinus:pMinus174 S=pMinus174 V*pMinus174 W:=by rw[←hUnion];exact Finset.prod_union hDis
  have hPlus:pPlus174 S=pPlus174 V*pPlus174 W:=by rw[←hUnion];exact Finset.prod_union hDis
  have hPhiW:a*P=b*F+B:=by rw[hProd,hMinus,hF] at hPhiS;dsimp[a,b];nlinarith only[hPhiS]
  have hSigW:g*G0=d*P+C:=by rw[hProd,hPlus,hG0] at hSigS;dsimp[d,g];nlinarith only[hSigS]
  have hb:0  <  b:=Nat.mul_pos (Nat.mul_pos hp0 hFV) (by positivity)
  have hg:0  <  g:=Nat.mul_pos (Nat.mul_pos hg0 hGV) (by positivity)
  have hv:0   <   v:=Nat.div_gcd_pos_of_pos_right a hb
  have hw:0   <   w:=Nat.div_gcd_pos_of_pos_right d hg
  have hL:0   <   L:=Nat.lcm_pos hv hw
  have hG:0   <   G:=Nat.gcd_pos_of_pos_right U hC
  have haW:W0∣a:=by dsimp[a,A]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hdW:W0∣d:=by
    dsimp[d,D]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide:2≠0)) _) _
  have hWCop:W0.Coprime (b*g):=
    repeated_primes_coprime238 hR hp hq hrp hpq hB hBr hBM haW hdW hPhiW hSigW
  have hUb : U.Coprime b := by
    apply Nat.coprime_prod_left_iff.mpr
    intro t ht
    have htp:t.Prime:=Nat.prime_of_mem_primeFactors (hV ht)
    apply htp.coprime_iff_not_dvd.mpr
    intro htb
    have htU:t∣U:=Finset.dvd_prod_of_mem (fun t:ℕ=>t) ht
    have hta:t∣a:=dvd_mul_of_dvd_right htU A
    have J:=Nat.dvd_sub (dvd_mul_of_dvd_left hta P) (dvd_mul_of_dvd_left htb F)
    rw[hPhiW,Nat.add_sub_cancel_left] at J
    have K:=Nat.le_of_dvd hB J
    have I:=hAbove t (hV ht)
    omega
  have hDvd0: b*g∣G*(D*B+A*C)*L :=
    (joint_content235 A D U b g B C P F G0
      hb hg hC hUb hPhiW hSigW).2.2
  have hE:D*B+A*C=W0*(2*r*H):=cross_factor238 r p q B hr.one_le hBM
  rw[hE,show G*(W0*(2*r*H))*L=W0*(G*(2*r*H)*L) by ring] at hDvd0
  have hDvd:b*g∣G*(2*r*H)*L:=hWCop.symm.dvd_of_dvd_mul_left hDvd0
  have hCross:b*g ≤ G*(2*r*H)*L:=Nat.le_of_dvd (by positivity) hDvd
  have hNear:31*U ≤ 32*pMinus174 V:=near_phi_prefix238 S V r p q B hR hrp hpq hBr hS2 hV hPhiS
  have hBg0:961*r^3*W0^3*U^2 ≤ 1024*((β*pMinus174 V)*(γ*pPlus174 V)):=by
    change 31*r*W0 ≤ 32*β at hBcoef
    change r^2*W0^2 ≤ γ at hGcoef
    have I:=Nat.mul_le_mul (Nat.mul_le_mul hBcoef hGcoef) (Nat.mul_le_mul hNear hPG)
    nlinarith only[I]
  have hBG:b*g=((β*pMinus174 V)*(γ*pPlus174 V))*24^(h+l):=by
    dsimp[b,g]
    calc
      _=((β*pMinus174 V)*(γ*pPlus174 V))*((12^h*6^l)*(2^h*4^l)):=by ring
      _=_:=by rw[class_multiplier239]
  have hBg:961*r^3*W0^3*U^2*24^(h+l) ≤ 1024*(b*g):=by
    rw[hBG]
    have I:=Nat.mul_le_mul_right (24^(h+l)) hBg0
    nlinarith only[I]
  have hScaled:961*r^2*W0^3*U^2*24^(h+l) ≤ 2048*G*H*L:=by
    have J:=Nat.mul_le_mul_left 1024 hCross
    have I:r*(961*r^2*W0^3*U^2*24^(h+l)) ≤ r*(2048*G*H*L):=by nlinarith only[hBg,J]
    exact Nat.le_of_mul_le_mul_left I hr.pos
  have h3U:(3:ℕ).Coprime U:=by
    apply Nat.coprime_prod_right_iff.mpr
    intro t ht
    have htP:=Nat.prime_of_mem_primeFactors (hV ht)
    have hct:t.Coprime 3:=htP.coprime_iff_not_dvd.mpr (fun H=>by
      have K:=Nat.le_of_dvd (by decide:0  <  3) H
      have I:=hAbove t (hV ht)
      omega)
    exact hct.symm
  have h3G:3*G∣C:=carrier_divisor238 U C 3 hC3 h3U
  have h3GC:3*G ≤ C:=Nat.le_of_dvd hC h3G
  change 32*H ≤ 33*r^4 at hHcap
  change 32*C ≤ 33*r^4 at hCcap
  have hGcap:96*G ≤ 33*r^4:=by
    have I:=Nat.mul_le_mul_left 32 h3GC
    nlinarith only[I,hCcap]
  have hGH:3072*G*H ≤ 1089*r^8:=by
    have I:=Nat.mul_le_mul hGcap hHcap
    nlinarith only[I]
  have hRatio:181629*U^2*24^(h+l) ≤ 2178*L:=by
    have I:=Nat.mul_le_mul_left 3 hScaled
    have J:=Nat.mul_le_mul_right (2*L) hGH
    have K:=Nat.mul_le_mul_left (2883*r^2*U^2*24^(h+l)) hW63
    have E:r^8*(181629*U^2*24^(h+l))≤r^8*(2178*L):=by nlinarith only[I,J,K]
    exact Nat.le_of_mul_le_mul_left E (by positivity)
  have hBigger:83*U^2*24^(h+l)  <  L:=by
    have I:0  <  U^2*24^(h+l):=by positivity
    have J:181629*(U^2*24^(h+l)) ≤ 2178*L:=by nlinarith only[hRatio]
    have K:83*(U^2*24^(h+l)) < L:=by omega
    nlinarith only[K]
  have hpI:(a:ℤ)*P=(b:ℤ)*F+B:=by exact_mod_cast hPhiW
  have hsI':(g:ℤ)*G0=(d:ℤ)*P+C:=by exact_mod_cast hSigW
  have hsI:(d:ℤ)*P=(g:ℤ)*G0+(-(C:ℤ)):=by linarith
  have Rp:=signed_moment_residue234 a b P F B hb hpI
  have Rs:=signed_moment_residue234 d g P G0 (-(C:ℤ)) hg hsI
  have hRes:P%L=z:=by
    have J:=combined_residue235 v w P hv hw
    change P%v=productResidue234 a b B at Rp
    change P%w=productResidue234 d g (-(C:ℤ)) at Rs
    rw[Rp,Rs] at J
    exact J
  have hRec (hLt:P   <   L):P  <  L ∧ P=z:=⟨hLt,by rwa[Nat.mod_eq_of_lt hLt] at hRes⟩
  have hURec (hPU:P≤83*U^2*24^(h+l)):P  <  L ∧ P=z:=hRec (hPU.trans_lt hBigger)
  change (12^h*6^l∣pMinus174 W) ∧ (2^h*4^l∣pPlus174 W) ∧ (P:ZMod 12)=(7:ZMod 12)^l ∧ W0.Coprime (b*g) ∧ U.Coprime b ∧ b*g∣G*(2*r*H)*L ∧
    961*r^2*W0^3*U^2*24^(h+l) ≤ 2048*G*H*L ∧ 181629*U^2*24^(h+l) ≤ 2178*L ∧ 83*U^2*24^(h+l)  <  L ∧ P%L=z ∧ _
  obtain ⟨hFreeD,hFreeCo,hFreeMax⟩:=freeCarrier_max238 U C hC.ne'
  refine ⟨⟨F,hF⟩,⟨G0,hG0⟩,hProdClass,hWCop,hUb,hDvd,hScaled,hRatio,hBigger,hRes,hFreeD,hFreeCo,hFreeMax,hURec,?_,?_⟩
  · intro E hE hCo
    have hEG:E*G∣C:=carrier_divisor238 U C E hE hCo
    have hEGC:E*G ≤ C:=Nat.le_of_dvd hC hEG
    have I:=Nat.mul_le_mul_right E hScaled
    have J:=Nat.mul_le_mul_right (2048*H*L) hEGC
    have hBound:961*r^2*W0^3*U^2*24^(h+l)*E ≤ 2048*H*C*L:=by nlinarith only[I,J]
    refine ⟨hEG,hBound,?_,?_⟩
    · intro hSmall
      apply hRec
      exact Nat.lt_of_mul_lt_mul_left (hSmall.trans_le hBound)
    · intro T j hT hTop hBot hCard hBudget
      have hUp:T^V.card≤U:=by
        calc
          _=∏ _t∈V,T:=by simp
          _≤U:=by dsimp[U,pProd174];exact Finset.prod_le_prod' hTop
      have hPp:P≤T^W.card:=by
        calc
          _≤∏ _t∈W,T:=by dsimp[P,pProd174];exact Finset.prod_le_prod' hBot
          _=_:=by simp
      have hUp2:T^(2*V.card)≤U^2:=by
        rw[mul_comm 2 V.card,pow_mul]
        exact Nat.pow_le_pow_left hUp _
      have hCap:P≤T^j*U^2:=by
        calc
          P≤T^W.card:=hPp
          _≤T^(2*V.card+j):=Nat.pow_le_pow_right hT hCard
          _=T^j*T^(2*V.card):=by rw[pow_add,mul_comm]
          _≤T^j*U^2:=Nat.mul_le_mul_left _ hUp2
      have I:=Nat.mul_le_mul_left (2048*H*C) hCap
      change 2048*H*C*T^j < 961*r^2*W0^3*24^(h+l)*E at hBudget
      have J:=Nat.mul_lt_mul_of_pos_right hBudget (show 0 < U^2 by positivity)
      have hSmall:2048*H*C*P < 961*r^2*W0^3*U^2*24^(h+l)*E:=by nlinarith only[I,J]
      exact hRec (Nat.lt_of_mul_lt_mul_left (hSmall.trans_le hBound))
  · intro T hT hTop hBot hCard
    apply hURec
    have I:=cubic_card_free235 V W T hT hTop hBot hCard
    have J:=Nat.mul_le_mul_left (83*U^2) (Nat.succ_le_of_lt (show 0 < 24^(h+l) by positivity))
    have K:=Nat.mul_le_mul_right (U^2) (show 1≤83 by decide)
    nlinarith only[I,J,K]


end Pair78

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R96
open scoped BigOperators ArithmeticFunction.sigma
open ArithmeticFunction

private def HeightSector174 (u r j d:ℕ):Prop :=
  j=1 ∧ d=1 ∧ 4096 ≤ r ∧ ∃ p q m:ℕ,
    p.Prime ∧ q.Prime ∧ r < p ∧ p < q ∧ m≠0 ∧
    p.Coprime m ∧ q.Coprime m ∧ u=p^2*q^2*m ∧
    (∀ t∈m.primeFactors,m.factorization t=1)

def H1 : Prop :=
  ∀ u r s j d : ℕ, Odd u → 1  <  u →
    r.Prime → s.Prime → r ≠ s → r % 4 = 3 → s % 8 = 3 →
    1  ≤  j → d % 4 = 1 → u + 6 = r ^ (2 * j) * s ^ d →
    (u + 6).totient = u.totient + 12 →
    σ 1 (u + 6) = σ 1 u + 4 →
    3  ≤  (u.primeFactors.filter fun q => Odd (u.factorization q)).card →
    ¬HeightSector174 u r j d → False

def H2 : Prop :=
  ∀ u r s j d : ℕ, Odd u → 1  <  u →
    r.Prime → s.Prime → r ≠ s → r % 4 = 3 → s % 8 = 3 →
    1  ≤  j → d % 4 = 1 → u + 6 = r ^ (2 * j) * s ^ d →
    (u + 6).totient = u.totient + 12 →
    σ 1 (u + 6) = σ 1 u + 4 →
    3  ≤  (u.primeFactors.filter fun q => Odd (u.factorization q)).card →
    HeightSector174 u r j d →
    u < r^6*Pair78.rootCap174 r → s ≤ r^4*Pair78.rootCap174 r →
    (∃ p q m B:ℕ,p.Prime ∧ q.Prime ∧ r < p ∧ p < q ∧ 1 < m ∧
      p.Coprime m ∧ q.Coprime m ∧ u=p^2*q^2*m ∧
      (∀ t∈m.primeFactors,m.factorization t=1) ∧
      0 < B ∧ B < r ∧ B*(p*q)=Pair78.carrier152 r ∧
      m.primeFactors.card < 4*Nat.clog 2 r+2 ∧
      m ≤ (Pair78.beta154 r p q*m.primeFactors.card)^(2^m.primeFactors.card-1) ∧
      m ≤ Pair78.rootCap174 r ∧
      Pair78.PrefixRules174 m.primeFactors ((r-1)*(p*q)) (Pair78.beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (Pair78.gamma154 r p q) (Pair78.sigmaCarrier154 r) ∧
      Pair78.ThirdRecovery238 m.primeFactors r p q B ∧
      Pair78.ClassRecovery239 m.primeFactors r p q B) → False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1.H2 := by
  intro outside inside u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc
  by_cases h:HeightSector174 u r j d
  · have H:=h
    obtain ⟨hj1,hd1,hR,p,q,m,hp,hq,hrp,hpq,hm0,hcp,hcq,hU,he⟩:=H
    have hCard:=Pair78.cofactor_card156 hp.pos hq.pos hm0 hU hc
    have hm8:=Pair78.cofactor_size158 hm0 he hCard
    have hm:1 < m:=by omega
    have hab':u+6=r^2*s:=by simpa[hj1,hd1] using hab
    obtain ⟨B,hB,hBr,hBM,hK,hmBound,hmCap,huBound,hsBound,hRules⟩:=
      Pair78.finite_height174 hr hs hrs hp hq hrp hpq hR hu hm he hcp hcq hU hab' hphi hsig
    obtain ⟨hP,hS⟩:=Pair78.moments154 hr hs hrs hp hq hpq.ne hcp hcq hU hab' hphi hsig hBM
    have hThird:=Pair78.third_recovery238 hr hp hq hrp hpq hR hm0 he hCard hB hBr hBM hP hS
    have hClass:=Pair78.class_recovery239 hr hp hq hrp hpq hR hm0 he hCard hB hBr hBM hP hS
    exact inside u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc h huBound hsBound
      ⟨p,q,m,B,hp,hq,hrp,hpq,hm,hcp,hcq,hU,he,hB,hBr,hBM,hK,hmBound,hmCap,hRules,hThird,hClass⟩
  · exact outside u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc h

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R96
