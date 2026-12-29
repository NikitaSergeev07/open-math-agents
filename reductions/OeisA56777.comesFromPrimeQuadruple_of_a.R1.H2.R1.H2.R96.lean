import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1
/-!
Constructive finite-height reduction for the large ordered two-square sector
of A056777. Credit: @para1lel PR #355576, @eruannaarte PR #400643 for the
overlapping two-square shape and residue bounds. Prior local carrier and
dyadic-support lemmas are rederived here, not claimed as new. The new
argument shows every proper subproduct stays strictly below both moment
crossing thresholds and gives an explicit upper bound on the least remaining
prime using its positive integer deficit; induction yields finite total height
at every fixed upper base. No finite global cutoff or full proof is claimed.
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
        ((r^2+r+1)*(p*q)^2) (Pair78.gamma154 r p q) (Pair78.sigmaCarrier154 r)) → False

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
    exact inside u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc h huBound hsBound
      ⟨p,q,m,B,hp,hq,hrp,hpq,hm,hcp,hcq,hU,he,hB,hBr,hBM,hK,hmBound,hmCap,hRules⟩
  · exact outside u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc h

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R96
