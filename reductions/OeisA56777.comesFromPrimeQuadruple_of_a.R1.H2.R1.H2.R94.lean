import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1
/-
Second-order determinant bound for every omitted set of at least two
squarefree cofactor primes in the large ordered two-square sector of A056777.
The paired plus/minus products cancel the linear reciprocal terms; the
result gives a positive integer determinant and a quadratic bound on the
least omitted prime. Credit @para1lel #355576 and @eruannaarte #400643 for
overlapping shape reductions. Earlier moment/carrier helpers are rederived,
not claimed as new. R225 uses the simultaneous least-pair bound in a genuine recursive cofactor
height estimate. For every prefix product P and omitted support size n,
a pair step grows P to at most K P^3, where K=4*2^k*beta*gamma and k
is the total support size. From any prefix, for even n the final
cofactor m satisfies K*m^2 <= (K*P^2)^(3^(n/2)); for odd n it satisfies
m <= (K*P^2)^(3^(n/2)). The coefficient may be replaced by
Q=(2*k*(k-1)+8*k+3)*beta*gamma if every factor is at least k.
Reusing the cofactor-above and dyadic-support arguments of R93 and R96,
respectively, proves that this polynomial coefficient always applies
in the actual sector. This reduces the exponent growth of the prior
one-factor height bound. R227: keep the common factor e of both moment coefficients and the
power 2^|U| contributed by the odd prefix in the determinant. With
K=(2*k*(k-1)+8*k+3)*beta*(gamma/e) and the rational weight
V(U)=K*P(U)^2/2^(|U|+1), adjoining two least omitted factors gives
V(U')<=V(U)^3 exactly. This yields a weighted height bound for every
prefix, with exponent 3^(n/2) for even n and a final singleton bound
for odd n. In the actual branch e=gcd(beta,gamma), with r|e,
so at least the common r factor is removed from the coefficient in
addition to the accumulated dyadic factor.
No global proof of A056777 is claimed.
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

/-- The symmetric difference removes all first-order reciprocal losses.
    Integer recurrence keeps both the even and odd remainders nonnegative. -/
theorem even_odd176 (S:Finset ℕ)(t:ℕ)(ht:2 ≤ t)(h:∀ v∈S,t≤v) :
    ∃ E O:ℕ,pPlus174 S+pMinus174 S=2*pProd174 S+E ∧
      pPlus174 S=pMinus174 S+O ∧
      E*t^2+O*t≤2*(2^S.card-1)*pProd174 S ∧
      (S.Nonempty→2≤O) ∧ (2≤S.card→2≤E) ∧
      (S.card≤t → E*t^2≤2*S.card*(S.card-1)*pProd174 S ∧ O*t≤4*S.card*pProd174 S) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,by simp[pPlus174,pMinus174,pProd174],by simp[pPlus174,pMinus174],by simp,by simp,by simp,by simp⟩
  | @insert x S hx ih =>
    have hxT:t≤x:=h x (Finset.mem_insert_self _ _)
    have hx1:1≤x:=by omega
    have hS:∀ v∈S,t≤v:=fun v hv=>h v (Finset.mem_insert_of_mem hv)
    have hTwo:∀ v∈S,2≤v:=fun v hv=>ht.trans (hS v hv)
    obtain ⟨hP,_,_,_,_⟩:=prod_pos174 S hTwo
    obtain ⟨E,O,hEven,hOdd,hW,hO,hE,hPoly⟩:=ih hS
    let P:=pProd174 S
    let K:=2*(2^S.card-1)
    have hP':1≤P:=by dsimp[P];omega
    have hXZ:(x-1)+1=x:=Nat.sub_add_cancel hx1
    have heq:pPlus174 (insert x S)+pMinus174 (insert x S)=2*pProd174 (insert x S)+(x*E+O):=by
      simp only[pPlus174,pMinus174,pProd174,Finset.prod_insert hx]
      change (x+1)*pPlus174 S+(x-1)*pMinus174 S=2*(x*pProd174 S)+(x*E+O)
      nlinarith only[congrArg (fun z:ℕ=>x*z) hEven,hOdd,congrArg (fun z:ℕ=>z*pMinus174 S) hXZ]
    have hoq:pPlus174 (insert x S)=pMinus174 (insert x S)+(x*O+E+2*P):=by
      simp only[pPlus174,pMinus174,Finset.prod_insert hx]
      change (x+1)*pPlus174 S=(x-1)*pMinus174 S+(x*O+E+2*P)
      dsimp[P]
      nlinarith only[congrArg (fun z:ℕ=>x*z) hOdd,hEven,congrArg (fun z:ℕ=>z*pMinus174 S) hXZ]
    have hWt: (x*E+O)*t^2+(x*O+E+2*P)*t≤x*(2*(E*t^2+O*t)+2*P):=by
      have I:O*t^2≤x*(O*t):=by
        have H:=Nat.mul_le_mul_right (O*t) hxT
        nlinarith only[H]
      have J:E*t≤x*(E*t^2):=by
        have T:1≤t:=by omega
        have H:=Nat.mul_le_mul_left (E*t) T
        have L:=Nat.mul_le_mul_right (E*t^2) hx1
        nlinarith only[H,L]
      have H:=Nat.mul_le_mul_right (2*P) hxT
      nlinarith only[I,J,H]
    have hScale:2*(E*t^2+O*t)+2*P≤(2*K+2)*P:=by
      dsimp[P,K]
      nlinarith only[hW]
    have hK: 2*(2^(insert x S).card-1)=2*K+2:=by
      rw[Finset.card_insert_of_notMem hx,pow_succ]
      dsimp[K]
      have hPow:0<(2:ℕ)^S.card:=pow_pos (by decide) _
      omega
    refine ⟨x*E+O,x*O+E+2*P,heq,hoq,?_,?_,?_,?_⟩
    · rw[hK]
      have hprod:pProd174 (insert x S)=x*P:=by simp[pProd174,Finset.prod_insert hx,P]
      rw[hprod]
      have H:=Nat.mul_le_mul_left x hScale
      nlinarith only[hWt,H]
    · intro _
      omega
    · intro hCard
      have hCardS:0<S.card:=by rw[Finset.card_insert_of_notMem hx] at hCard;omega
      have H:=hO (Finset.card_pos.mp hCardS)
      omega
    · intro hCardT
      rw[Finset.card_insert_of_notMem hx] at hCardT ⊢
      have hnT:S.card≤t:=by omega
      obtain ⟨hEP,hOP⟩:=hPoly hnT
      have hProd:pProd174 (insert x S)=x*P:=by simp[pProd174,Finset.prod_insert hx,P]
      rw[hProd]
      have hCoeffS:2*S.card*(S.card-1)+4*S.card=2*(S.card+1)*S.card:=by
        by_cases hZero:S.card=0
        · simp[hZero]
        · have hOne:1≤S.card:=by omega
          zify[hOne]
          ring
      have hEP':E*t^2≤2*S.card*(S.card-1)*P:=hEP
      have hOP':O*t≤4*S.card*P:=hOP
      have hES:2*S.card*(S.card-1)≤2*t^2:=by
        have H:=Nat.mul_le_mul hnT (show S.card-1≤t by omega)
        nlinarith only[H]
      have hEP2:E≤2*P:=by
        by_contra! hContra
        have H:=Nat.mul_lt_mul_of_pos_right hContra (pow_pos (show 0<t by omega) 2)
        have J:=Nat.mul_le_mul_right P hES
        nlinarith only[hEP',H,J]
      constructor
      · have I:O*t^2≤x*(O*t):=by
          have H:=Nat.mul_le_mul_right (O*t) hxT
          nlinarith only[H]
        have hSum:E*t^2+O*t≤(2*(S.card+1)*S.card)*P:=by
          rw[←hCoeffS]
          nlinarith only[hEP',hOP']
        have H:=Nat.mul_le_mul_left x hSum
        simp only[Nat.add_sub_cancel]
        nlinarith only[I,H]
      · have I:=Nat.mul_le_mul_left E hxT
        have J:=Nat.mul_le_mul_right (2*P) hxT
        have hSum:O*t+E+2*P≤4*(S.card+1)*P:=by
          nlinarith only[hOP',hEP2]
        have H:=Nat.mul_le_mul_left x hSum
        nlinarith only[I,J,H]

private theorem tail_product_sq176 (S:Finset ℕ)(t:ℕ)(ht:2≤t)(h:∀ v∈S,t≤v)(hN:2≤S.card):t^2≤pProd174 S:=by
  have hP:t^S.card≤pProd174 S:=by
    calc
      t^S.card=∏ _∈S,t:=by rw[Finset.prod_const]
      _≤pProd174 S:=Finset.prod_le_prod' h
  exact (Nat.pow_le_pow_right (by omega:0<t) hN).trans hP

/-- The general two-moment determinant is positive for every tail with at
    least two factors; unlike a one-moment bound its least-prime cap is quadratic. -/
theorem determinant176 (S:Finset ℕ)(a b d g B C t:ℕ)
    (ht:2≤t)(h:∀ v∈S,t≤v)(hN:2≤S.card)(hB:B<b)(hC:C<g)
    (hPhi:a*pProd174 S=b*pMinus174 S+B)
    (hSig:g*pPlus174 S=d*pProd174 S+C) :
    let L:=b*d+g*a-2*b*g
    0<L ∧ L*pProd174 S+b*C=b*g*(pPlus174 S+pMinus174 S-2*pProd174 S)+g*B ∧
      L*t^2<b*g*(2*(2^S.card-1)+1) ∧
      (S.card≤t → L*t^2<b*g*(2*S.card*(S.card-1)+1)) := by
  dsimp only
  obtain ⟨E,O,hE,hO,hBound,_,hE2,hPoly⟩:=even_odd176 S t ht h
  have hE2':2≤E:=hE2 hN
  let N:=pProd174 S
  let K:=2*(2^S.card-1)+1
  have hN2:t^2≤N:=tail_product_sq176 S t ht h hN
  have ht0:0<t:=by omega
  have hN0:0<N:=(pow_pos ht0 2).trans_le hN2
  have hb:0<b:=by omega
  have hg:0<g:=by omega
  have hbg:0<b*g:=Nat.mul_pos hb hg
  have hC':b*C<b*g:=Nat.mul_lt_mul_of_pos_left hC hb
  have hB':g*B<b*g:=by simpa[mul_comm] using Nat.mul_lt_mul_of_pos_left hB hg
  have hI:(b*d+g*a)*N+b*C=2*b*g*N+b*g*E+g*B:=by
    dsimp[N]
    linear_combination g*hPhi-b*hSig+(b*g)*hE
  have hDet:2*b*g<b*d+g*a:=by
    by_contra! hContra
    have H:=Nat.mul_le_mul_right N hContra
    have J:=Nat.mul_le_mul_left (b*g) hE2'
    nlinarith only[hI,H,J,hC',hbg]
  let L:=b*d+g*a-2*b*g
  have hL:0<L:=by dsimp[L];omega
  have hLE:L*N+b*C=b*g*E+g*B:=by
    dsimp[L]
    zify[hDet.le] at hI ⊢
    linear_combination hI
  have hEeq:pPlus174 S+pMinus174 S-2*pProd174 S=E:=by omega
  refine ⟨hL,?_,?_,?_⟩
  · rw[hEeq];exact hLE
  · have hLT:L*N<b*g*(E+1):=by nlinarith only[hLE,hB']
    have hEN:E*t^2≤2*(2^S.card-1)*N:=by dsimp[N];omega
    have hEN':(E+1)*t^2≤K*N:=by dsimp[K];nlinarith only[hEN,hN2]
    have I:=Nat.mul_lt_mul_of_pos_right hLT (pow_pos ht0 2)
    have J:=Nat.mul_le_mul_left (b*g) hEN'
    have H:(L*t^2)*N<(b*g*K)*N:=by nlinarith only[I,J]
    exact Nat.lt_of_mul_lt_mul_right H
  · intro hnT
    have hLT:L*N<b*g*(E+1):=by nlinarith only[hLE,hB']
    have hEN:E*t^2≤2*S.card*(S.card-1)*N:=(hPoly hnT).1
    have hEN':(E+1)*t^2≤(2*S.card*(S.card-1)+1)*N:=by nlinarith only[hEN,hN2]
    have I:=Nat.mul_lt_mul_of_pos_right hLT (pow_pos ht0 2)
    have J:=Nat.mul_le_mul_left (b*g) hEN'
    have H:(L*t^2)*N<(b*g*(2*S.card*(S.card-1)+1))*N:=by nlinarith only[I,J]
    exact Nat.lt_of_mul_lt_mul_right H

/-- The determinant certificate for every complement of size at least two. -/
private def QuadRules176 (S:Finset ℕ)(A β B D γ C:ℕ):Prop :=
  ∀ (U:Finset ℕ) (t:ℕ),U⊆S → 2≤(S\U).card → 2≤t → (∀ v∈S\U,t≤v) →
    let V:=S\U
    let a:=A*pProd174 U
    let b:=β*pMinus174 U
    let d:=D*pProd174 U
    let g:=γ*pPlus174 U
    let L:=b*d+g*a-2*b*g
    0<L ∧ L*pProd174 V+b*C=b*g*(pPlus174 V+pMinus174 V-2*pProd174 V)+g*B ∧
      L*t^2<b*g*(2*(2^V.card-1)+1) ∧
      (V.card≤t → L*t^2<b*g*(2*V.card*(V.card-1)+1))

theorem quad_rules176 (S:Finset ℕ)(A β B D γ C:ℕ)
    (h:∀ v∈S,2 ≤ v)(_hB:0 < B)(hBβ:B < β)(_hC0:0 < C)(hC:C < γ)
    (hPhi:A*pProd174 S=β*pMinus174 S+B)
    (hSig:γ*pPlus174 S=D*pProd174 S+C):
    QuadRules176 S A β B D γ C:=by
  intro U t hU hCard ht hMin
  dsimp only
  let V:=S\U
  have hUnion:U∪V=S:=Finset.union_sdiff_of_subset hU
  have hDis:Disjoint U V:=Finset.disjoint_sdiff
  have hU2:∀ v∈U,2 ≤ v:=fun v hv=>h v (hU hv)
  obtain ⟨_,hF,hG,_,_⟩:=prod_pos174 U hU2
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
  have hB':B<β*pMinus174 U:=hBβ.trans_le (by simpa using Nat.mul_le_mul_left β hF)
  have hC':C<γ*pPlus174 U:=hC.trans_le (by simpa using Nat.mul_le_mul_left γ hG)
  exact determinant176 V _ _ _ _ B C t ht hMin hCard hB' hC' hPhi' hSig'


/-- The even reciprocal-product defect with the two least factors
peeled simultaneously. This retains both factors, instead of
substituting the smaller factor twice. If a third factor exists,
the pair deficit L*x*y-2*b*g is strictly positive and bounds the
least factor of the residual tail. -/
theorem ordered_pair_det221 (T : Finset ℕ) (a b d g B C x y : ℕ)
    (hx : 2 ≤ x) (hxy : x < y) (hT : ∀ v∈T,y ≤ v)
    (hB : B < b) (hC : C < g)
    (hPhi : a*(x*y*pProd174 T)=b*((x-1)*(y-1)*pMinus174 T)+B)
    (hSig : g*((x+1)*(y+1)*pPlus174 T)=d*(x*y*pProd174 T)+C) :
    let L:=b*d+g*a-2*b*g
    let J:=L*x*y-2*b*g
    0 < L ∧ b*g < L*x*y ∧ L*x*y < b*g*(4*(2^T.card-1)+3) ∧
    (T.card ≤ y → L*x*y < b*g*(2*T.card*(T.card-1)+8*T.card+3)) ∧
    (T.Nonempty → 2*b*g < L*x*y ∧
      ∀ z : ℕ, y ≤ z → (∀ v∈T,z ≤ v) →
        J*z < b*g*((x+y)*2*(2^T.card-1)+1) ∧
        (T.card ≤ z → J*z < b*g*((x+1)*2*T.card*(T.card-1)+(x+y)*4*T.card+1))) := by
  dsimp only
  let L:=b*d+g*a-2*b*g
  let J:=L*x*y-2*b*g
  change 0 < L ∧ b*g < L*x*y ∧ L*x*y < b*g*(4*(2^T.card-1)+3) ∧
    (T.card ≤ y → L*x*y < b*g*(2*T.card*(T.card-1)+8*T.card+3)) ∧
    (T.Nonempty → 2*b*g < L*x*y ∧
      ∀ z : ℕ, y ≤ z → (∀ v∈T,z ≤ v) →
        J*z < b*g*((x+y)*2*(2^T.card-1)+1) ∧
        (T.card ≤ z → J*z < b*g*((x+1)*2*T.card*(T.card-1)+(x+y)*4*T.card+1)))
  let P:=pProd174 T
  let F:=pMinus174 T
  let G:=pPlus174 T
  have hP : 0 < P := (prod_pos174 T (fun v hv=>by have := hT v hv;omega)).1
  obtain ⟨E,O,hEven,hOdd,hBound,hO,_,hPoly⟩:=even_odd176 T y (by omega) hT
  change G+F=2*P+E at hEven
  change G=F+O at hOdd
  change a*(x*y*P)=b*((x-1)*(y-1)*F)+B at hPhi
  change g*((x+1)*(y+1)*G)=d*(x*y*P)+C at hSig
  let W:=(x*y+1)*E+(x+y)*O
  -- The full identity includes the contribution of the distinguished pair.
  have hS : (x+1)*(y+1)*G+(x-1)*(y-1)*F=2*x*y*P+W+2*P := by
    dsimp [W]
    zify [show 1 ≤ x by omega,show 1 ≤ y by omega] at hEven hOdd ⊢
    linear_combination ((x:ℤ)*y+1)*hEven+((x:ℤ)+y)*hOdd
  have hI : (b*d+g*a)*(x*y*P)+b*C=2*b*g*(x*y*P)+b*g*(W+2*P)+g*B := by
    linear_combination g*hPhi-b*hSig+(b*g)*hS
  have hb : 0 < b := by omega
  have hg : 0 < g := by omega
  have hbg : 0 < b*g := Nat.mul_pos hb hg
  have hBC : b*C < b*g := Nat.mul_lt_mul_of_pos_left hC hb
  have hGB : g*B < b*g := by simpa [mul_comm] using Nat.mul_lt_mul_of_pos_left hB hg
  have hBCP : b*C < b*g*P := hBC.trans_le (by simpa using Nat.mul_le_mul_left (b*g) (show 1 ≤ P by omega))
  have hGBP : g*B < b*g*P := hGB.trans_le (by simpa using Nat.mul_le_mul_left (b*g) (show 1 ≤ P by omega))
  have hDet : 2*b*g < b*d+g*a := by
    by_contra! H
    have I := Nat.mul_le_mul_right (x*y*P) H
    have K := Nat.mul_le_mul_left (b*g) (show 2*P ≤ W+2*P by omega)
    nlinarith only[hI,I,K,hBCP]
  have hL : 0 < L := by dsimp [L];omega
  have hEq : L*x*y*P+b*C=b*g*(W+2*P)+g*B := by
    have HL : L+2*b*g=b*d+g*a := by dsimp [L];omega
    rw [←HL] at hI
    nlinarith only[hI]
  have hLow : b*g < L*x*y := by
    by_contra! H
    have I := Nat.mul_le_mul_right P H
    have K := Nat.mul_le_mul_left (b*g) (show 2*P ≤ W+2*P by omega)
    nlinarith only[hEq,I,K,hBCP]
  have hxY : x*y+1 ≤ y^2 := by
    have I := Nat.mul_le_mul_right y (show x+1 ≤ y by omega)
    nlinarith only[I,show 1 ≤ y by omega]
  have hWE : W ≤ E*y^2+2*(O*y) := by
    have I := Nat.mul_le_mul_right E hxY
    have K := Nat.mul_le_mul_right O (show x+y ≤ 2*y by omega)
    dsimp [W]
    nlinarith only[I,K]
  have upper {K : ℕ} (hW : W ≤ K*P) : L*x*y < b*g*(K+3) := by
    have I := Nat.mul_le_mul_left (b*g) hW
    have II : L*x*y*P < b*g*(K+3)*P := by nlinarith only[hEq,I,hGBP,Nat.zero_le (b*C)]
    exact Nat.lt_of_mul_lt_mul_right II
  have hExp : W ≤ (4*(2^T.card-1))*P := by
    change E*y^2+O*y ≤ 2*(2^T.card-1)*P at hBound
    nlinarith only[hWE,hBound,show 0 ≤ E*y^2 by omega]
  have hPol : T.card ≤ y → W ≤ (2*T.card*(T.card-1)+8*T.card)*P := by
    intro hn
    obtain ⟨I,K⟩:=hPoly hn
    change E*y^2≤2*T.card*(T.card-1)*P at I
    change O*y≤4*T.card*P at K
    nlinarith only[hWE,I,K]
  refine ⟨hL,hLow,upper hExp,fun hn=>upper (hPol hn),?_⟩
  intro hNon
  have hO2 : 2 ≤ O := hO hNon
  have hW1 : 1 ≤ W := by
    have H := Nat.mul_le_mul_left (x+y) hO2
    have H1 : 1 ≤ (x+y)*2 := by omega
    have H2 : 1 ≤ (x+y)*O := H1.trans H
    dsimp [W]
    omega
  have hLow2 : 2*b*g < L*x*y := by
    by_contra! H
    have I := Nat.mul_le_mul_right P H
    have K := Nat.mul_le_mul_left (b*g) hW1
    nlinarith only[hEq,I,K,hBC,hbg]
  refine ⟨hLow2,?_⟩
  intro z hyz hZ
  have hz : 2 ≤ z := by omega
  have hJ : 0 < J := by dsimp [J];omega
  have hJE : J+2*b*g=L*x*y := by dsimp [J];omega
  have hJEq : J*P+b*C=b*g*W+g*B := by
    nlinarith only[hEq,congrArg (fun n:ℕ=>n*P) hJE]
  obtain ⟨v,hv⟩:=hNon
  have hV : v ∣ P := Finset.dvd_prod_of_mem _ hv
  have hZP : z ≤ P := (hZ v hv).trans (Nat.le_of_dvd hP hV)
  obtain ⟨E',O',hEven',hOdd',hBZ,_,_,hPZ⟩:=even_odd176 T z hz hZ
  change G+F=2*P+E' at hEven'
  change G=F+O' at hOdd'
  have hEE : E'=E := by omega
  have hOO : O'=O := by omega
  subst E'
  subst O'
  change E*z^2+O*z ≤ 2*(2^T.card-1)*P at hBZ
  have hXZ : x*y+1 ≤ (x+1)*z := by
    have I := Nat.mul_le_mul_left x hyz
    nlinarith only[I,show 1 ≤ z by omega]
  have hWZ : W*z ≤ (x+1)*(E*z^2)+(x+y)*(O*z) := by
    have I := Nat.mul_le_mul_right (E*z) hXZ
    dsimp [W]
    nlinarith only[I]
  have hWZ' : W*z ≤ (x+y)*(E*z^2+O*z) := by
    have I := Nat.mul_le_mul_right (E*z^2) (show x+1 ≤ x+y by omega)
    nlinarith only[hWZ,I]
  have hGBZ : (g*B)*z < b*g*P := by
    have I := Nat.mul_lt_mul_of_pos_right hGB (show 0 < z by omega)
    exact I.trans_le (Nat.mul_le_mul_left (b*g) hZP)
  have upperZ {K : ℕ} (hW : W*z ≤ K*P) : J*z < b*g*(K+1) := by
    have I := Nat.mul_le_mul_left (b*g) hW
    have EQ := congrArg (fun n:ℕ=>n*z) hJEq
    have Q : J*z*P < b*g*(K+1)*P := by
      nlinarith only[I,EQ,hGBZ,Nat.zero_le (b*C*z)]
    exact Nat.lt_of_mul_lt_mul_right Q
  constructor
  · have K := Nat.mul_le_mul_left (x+y) hBZ
    apply upperZ
    nlinarith only[hWZ',K]
  · intro hn
    obtain ⟨I,K⟩:=hPZ hn
    change E*z^2 ≤ 2*T.card*(T.card-1)*P at I
    change O*z ≤ 4*T.card*P at K
    have H1 := Nat.mul_le_mul_left (x+1) I
    have H2 := Nat.mul_le_mul_left (x+y) K
    apply upperZ
    nlinarith only[hWZ,H1,H2]

/-- Joint least-pair and third-factor constraints for every omitted tail. -/
private def PairRules221 (S : Finset ℕ) (A β B D γ C : ℕ) : Prop :=
  ∀ (U T : Finset ℕ) (x y : ℕ), U⊆S → S\U=insert x (insert y T) →
    x∉T → y∉T → 2 ≤ x → x < y → (∀ v∈T,y ≤ v) →
    let a:=A*pProd174 U
    let b:=β*pMinus174 U
    let d:=D*pProd174 U
    let g:=γ*pPlus174 U
    let L:=b*d+g*a-2*b*g
    let J:=L*x*y-2*b*g
    0 < L ∧ b*g < L*x*y ∧ L*x*y < b*g*(4*(2^T.card-1)+3) ∧
    (T.card ≤ y → L*x*y < b*g*(2*T.card*(T.card-1)+8*T.card+3)) ∧
    (T.Nonempty → 2*b*g < L*x*y ∧
      ∀ z : ℕ, y ≤ z → (∀ v∈T,z ≤ v) →
        J*z < b*g*((x+y)*2*(2^T.card-1)+1) ∧
        (T.card ≤ z → J*z < b*g*((x+1)*2*T.card*(T.card-1)+(x+y)*4*T.card+1)))

theorem pair_rules221 (S : Finset ℕ) (A β B D γ C : ℕ)
    (h : ∀ v∈S,2 ≤ v) (hB : B < β) (hC : C < γ)
    (hPhi : A*pProd174 S=β*pMinus174 S+B)
    (hSig : γ*pPlus174 S=D*pProd174 S+C) :
    PairRules221 S A β B D γ C := by
  intro U T x y hU hXY hxT hyT hx hxy hT
  dsimp only
  let V:=S\U
  have hUnion:U∪V=S:=Finset.union_sdiff_of_subset hU
  have hDis:Disjoint U V:=Finset.disjoint_sdiff
  obtain ⟨_,hF,hG,_,_⟩:=prod_pos174 U (fun v hv=>h v (hU hv))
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
  have hxIns : x∉insert y T := by simp [hxy.ne,hxT]
  change V=insert x (insert y T) at hXY
  rw [hProd,hMinus,hXY] at hPhi
  rw [hProd,hPlus,hXY] at hSig
  simp only [pProd174,pMinus174,pPlus174,Finset.prod_insert hxIns,Finset.prod_insert hyT] at hPhi hSig
  have hPhi' : (A*pProd174 U)*(x*y*pProd174 T)=(β*pMinus174 U)*((x-1)*(y-1)*pMinus174 T)+B := by
    simpa only [pProd174,pMinus174,mul_assoc] using hPhi
  have hSig' : (γ*pPlus174 U)*((x+1)*(y+1)*pPlus174 T)=(D*pProd174 U)*(x*y*pProd174 T)+C := by
    simpa only [pProd174,pPlus174,mul_assoc] using hSig
  have hB' : B < β*pMinus174 U := hB.trans_le (by simpa using Nat.mul_le_mul_left β hF)
  have hC' : C < γ*pPlus174 U := hC.trans_le (by simpa using Nat.mul_le_mul_left γ hG)
  exact ordered_pair_det221 T _ _ _ _ B C x y hx hxy hT hB' hC' hPhi' hSig'

/-- For any prefix, its plus and minus products have combined size
at most the square of its ordinary product. -/
private theorem pm_square225 (U : Finset ℕ) :
    pMinus174 U*pPlus174 U≤pProd174 U^2 := by
  unfold pMinus174 pPlus174 pProd174
  rw [←Finset.prod_mul_distrib,pow_two,←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro v hv
  by_cases h:v=0
  · simp[h]
  · have H:1≤v:=by omega
    zify[H]
    nlinarith

private theorem next_pair_cap225 (S : Finset ℕ) (A β B D γ C : ℕ)
    (hRules : PairRules221 S A β B D γ C) (U T : Finset ℕ) (x y : ℕ)
    (hU : U⊆S) (hXY : S\U=insert x (insert y T))
    (hxT : x∉T) (hyT : y∉T) (hx : 2≤x) (hxy : x<y)
    (hT : ∀ v∈T,y≤v) :
    x*y ≤ (4*2^S.card*β*γ)*pProd174 U^2 := by
  obtain ⟨hL,_,hCap,_,_⟩:=hRules U T x y hU hXY hxT hyT hx hxy hT
  let b:=β*pMinus174 U
  let g:=γ*pPlus174 U
  let L:=b*(D*pProd174 U)+g*(A*pProd174 U)-2*b*g
  change 0<L at hL
  change L*x*y<b*g*(4*(2^T.card-1)+3) at hCap
  have hTS:T⊆S := by
    intro v hv
    have H:v∈S\U := by rw[hXY]; simp[hv]
    exact (Finset.mem_sdiff.mp H).1
  have hPow:(2:ℕ)^T.card≤2^S.card :=
    Nat.pow_le_pow_right (by decide) (Finset.card_le_card hTS)
  have hPos:0<(2:ℕ)^T.card:=pow_pos (by decide) _
  have hK:4*(2^T.card-1)+3≤4*2^S.card:=by omega
  have hBG:b*g≤β*γ*pProd174 U^2:=by
    have H:=Nat.mul_le_mul_left (β*γ) (pm_square225 U)
    dsimp[b,g]
    nlinarith only[H]
  have hXYL:x*y≤L*x*y:=by
    have H:=Nat.mul_le_mul_right (x*y) (show 1≤L by omega)
    nlinarith only[H]
  have H:=Nat.mul_le_mul hBG hK
  calc
    x*y≤L*x*y:=hXYL
    _≤b*g*(4*(2^T.card-1)+3):=hCap.le
    _≤(β*γ*pProd174 U^2)*(4*2^S.card):=H
    _=_:=by ring

private theorem next_pair_poly225 (S : Finset ℕ) (A β B D γ C : ℕ)
    (hRules : PairRules221 S A β B D γ C) (hLarge : ∀ v∈S,S.card≤v)
    (U T : Finset ℕ) (x y : ℕ)
    (hU : U⊆S) (hXY : S\U=insert x (insert y T))
    (hxT : x∉T) (hyT : y∉T) (hx : 2≤x) (hxy : x<y)
    (hT : ∀ v∈T,y≤v) :
    x*y ≤ ((2*S.card*(S.card-1)+8*S.card+3)*β*γ)*pProd174 U^2 := by
  obtain ⟨hL,_,_,hCap,_⟩:=hRules U T x y hU hXY hxT hyT hx hxy hT
  have hyS:y∈S := by
    have H:y∈S\U:=by rw[hXY];simp
    exact (Finset.mem_sdiff.mp H).1
  have hTS:T⊆S := by
    intro v hv
    have H:v∈S\U:=by rw[hXY];simp[hv]
    exact (Finset.mem_sdiff.mp H).1
  have hCard:=Finset.card_le_card hTS
  have hC:=hCard.trans (hLarge y hyS)
  let b:=β*pMinus174 U
  let g:=γ*pPlus174 U
  let L:=b*(D*pProd174 U)+g*(A*pProd174 U)-2*b*g
  change 0<L at hL
  have hCap':L*x*y<b*g*(2*T.card*(T.card-1)+8*T.card+3):=hCap hC
  have hK:2*T.card*(T.card-1)+8*T.card+3≤2*S.card*(S.card-1)+8*S.card+3:=by
    have H:=Nat.mul_le_mul (Nat.mul_le_mul_left 2 hCard)
      (Nat.sub_le_sub_right hCard 1)
    omega
  have hBG:b*g≤β*γ*pProd174 U^2:=by
    have H:=Nat.mul_le_mul_left (β*γ) (pm_square225 U)
    dsimp[b,g]
    nlinarith only[H]
  have hXYL:x*y≤L*x*y:=by
    have H:=Nat.mul_le_mul_right (x*y) (show 1≤L by omega)
    nlinarith only[H]
  calc
    x*y≤L*x*y:=hXYL
    _≤b*g*(2*T.card*(T.card-1)+8*T.card+3):=hCap'.le
    _≤(β*γ*pProd174 U^2)*(2*S.card*(S.card-1)+8*S.card+3):=Nat.mul_le_mul hBG hK
    _=_:=by ring

private theorem last_single225 (S : Finset ℕ) (A β B : ℕ)
    (h : ∀ v∈S,2≤v) (hB : B<β)
    (hPhi : A*pProd174 S=β*pMinus174 S+B)
    (U : Finset ℕ) (x : ℕ) (hU : U⊆S) (hV : S\U={x}) :
    pProd174 S≤β*pProd174 U^2 := by
  have hxS:x∈S\U:=by rw[hV];simp
  have hxU:x∉U:=(Finset.mem_sdiff.mp hxS).2
  have hx:2≤x:=h x (Finset.mem_sdiff.mp hxS).1
  have hUnion:U∪(S\U)=S:=Finset.union_sdiff_of_subset hU
  have hDis:Disjoint U (S\U):=Finset.disjoint_sdiff
  have hProd:pProd174 S=pProd174 U*x:=by
    calc
      _=pProd174 (U∪(S\U)):=congrArg pProd174 hUnion.symm
      _=_:=by simp only[pProd174,hV,Finset.union_singleton,Finset.prod_insert hxU,mul_comm]
  have hMinus:pMinus174 S=pMinus174 U*(x-1):=by
    calc
      _=pMinus174 (U∪(S\U)):=congrArg pMinus174 hUnion.symm
      _=_:=by simp only[pMinus174,hV,Finset.union_singleton,Finset.prod_insert hxU,mul_comm]
  let b:=β*pMinus174 U
  let a:=A*pProd174 U
  let P:=pProd174 U
  have hU2:∀ v∈U,2≤v:=fun v hv=>h v (hU hv)
  obtain ⟨hP,hF,_,hFP,_⟩:=prod_pos174 U hU2
  have hbB:B<b:=hB.trans_le (by simpa using Nat.mul_le_mul_left β (show 1≤pMinus174 U by omega))
  have hEq:a*x=b*(x-1)+B:=by
    rw[hProd,hMinus] at hPhi
    dsimp[a,b]
    nlinarith only[hPhi]
  have hx1:(x-1)+1=x:=by omega
  have hEq':a*x+b=b*x+B:=by nlinarith only[hEq,congrArg (fun n:ℕ=>b*n) hx1]
  have hAB:a<b:=by
    by_contra! hContra
    have H:=Nat.mul_le_mul_right x hContra
    nlinarith only[hEq',H,hbB]
  have hX:x≤b:=by
    have H:=Nat.mul_le_mul_right x (show a+1≤b by omega)
    nlinarith only[hEq',H,Nat.zero_le B]
  have hbP:b≤β*P:=Nat.mul_le_mul_left β hFP
  rw[hProd]
  have H:=Nat.mul_le_mul_left P (hX.trans hbP)
  change P*x≤β*P^2
  nlinarith only[H]

/-- At each step the smallest two missing factors can be added together.
A uniform pair cap K*P² grows a prefix product P to at most K*P³.
This yields a three-power recurrence rather than two independent
doubling steps. For an odd number of missing factors, use the final
single-factor bound. -/
private theorem pair_height_ind225 (S : Finset ℕ) (A β B K : ℕ)
    (h : ∀ v∈S,2≤v) (hB : B<β) (hK : β≤K)
    (hPhi : A*pProd174 S=β*pMinus174 S+B)
    (hStep : ∀ (U T : Finset ℕ) (x y : ℕ), U⊆S →
      S\U=insert x (insert y T) → x∉T → y∉T → 2≤x → x<y →
      (∀ v∈T,y≤v) → x*y≤K*pProd174 U^2) :
    ∀ (n : ℕ) (U : Finset ℕ), U⊆S → (S\U).card=n →
      if n%2=0 then K*pProd174 S^2≤(K*pProd174 U^2)^(3^(n/2))
      else pProd174 S≤(K*pProd174 U^2)^(3^(n/2)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hU hN
    by_cases h0:n=0
    · have hEmpty : S\U=∅:=Finset.card_eq_zero.mp (hN.trans h0)
      have hUS : S⊆U:=Finset.sdiff_eq_empty_iff_subset.mp hEmpty
      have hEq : U=S:=Finset.Subset.antisymm hU hUS
      rw[h0,hEq]
      simp
    by_cases h1:n=1
    · obtain ⟨x,hx⟩:=Finset.card_eq_one.mp (hN.trans h1)
      have H:=last_single225 S A β B h hB hPhi U x hU hx
      have J:=Nat.mul_le_mul_right (pProd174 U^2) hK
      rw[h1]
      norm_num
      exact H.trans J
    let V:=S\U
    have hV2:2≤V.card:=by dsimp[V];omega
    have hV:V.Nonempty:=Finset.card_pos.mp (by omega)
    let x:=V.min' hV
    have hxV:x∈V:=Finset.min'_mem _ _
    let W:=V.erase x
    have hWcard:W.card=V.card-1:=Finset.card_erase_of_mem hxV
    have hW:W.Nonempty:=Finset.card_pos.mp (by omega)
    let y:=W.min' hW
    have hyW:y∈W:=Finset.min'_mem _ _
    let T:=W.erase y
    have hyV:y∈V:=Finset.mem_of_mem_erase hyW
    have hxy:x<y:=lt_of_le_of_ne (Finset.min'_le _ _ hyV)
      (Ne.symm (Finset.ne_of_mem_erase hyW))
    have hxS:x∈S:=(Finset.mem_sdiff.mp hxV).1
    have hyS:y∈S:=(Finset.mem_sdiff.mp hyV).1
    have hxU:x∉U:=(Finset.mem_sdiff.mp hxV).2
    have hyU:y∉U:=(Finset.mem_sdiff.mp hyV).2
    have hxT:x∉T:=by
      intro hxT
      exact Finset.notMem_erase x V (Finset.mem_of_mem_erase hxT)
    have hyT:y∉T:=Finset.notMem_erase _ _
    have hT:∀ v∈T,y≤v:=fun v hv=>Finset.min'_le _ _ (Finset.mem_of_mem_erase hv)
    have hXY:S\U=insert x (insert y T):=by
      change V=insert x (insert y (W.erase y))
      rw[Finset.insert_erase hyW]
      exact (Finset.insert_erase hxV).symm
    let U':=insert x (insert y U)
    have hU':U'⊆S:=by
      intro v hv
      simp only [U',Finset.mem_insert] at hv
      rcases hv with rfl|rfl|hv
      · exact hxS
      · exact hyS
      · exact hU hv
    have hRem:S\U'=T:=by
      ext v
      simp only [U',T,W,V,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert]
      tauto
    have hTcard:T.card=n-2:=by
      change (W.erase y).card=n-2
      rw[Finset.card_erase_of_mem hyW,hWcard]
      change (S\U).card-1-1=n-2
      omega
    have hP:pProd174 U'=x*y*pProd174 U:=by
      have H:x∉insert y U:=by simp[hxy.ne,hxU]
      simp only[U',pProd174,Finset.prod_insert H,Finset.prod_insert hyU]
      ring
    have hPair:=hStep U T x y hU hXY hxT hyT (h x hxS) hxy hT
    have hGrowth:pProd174 U'≤K*pProd174 U^3:=by
      rw[hP]
      have I:=Nat.mul_le_mul_right (pProd174 U) hPair
      nlinarith only[I]
    have hBase:K*pProd174 U'^2≤(K*pProd174 U^2)^3:=by
      have I:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left hGrowth 2)
      calc
        _≤K*(K*pProd174 U^3)^2:=I
        _=_:=by ring
    have hNC:(S\U').card=n-2:=by rw[hRem,hTcard]
    have hRec:=ih (n-2) (by omega) U' hU' hNC
    have hHalf:(n-2)/2+1=n/2:=by omega
    have hPower:3^(n/2)=3*3^((n-2)/2):=by rw[←hHalf,pow_succ];ring
    have hPow:=Nat.pow_le_pow_left hBase (3^((n-2)/2))
    rw[←pow_mul,←hPower] at hPow
    have hParity:(n-2)%2=n%2:=by omega
    rw[hParity] at hRec
    split_ifs at hRec ⊢ with hEven
    · exact hRec.trans hPow
    · exact hRec.trans hPow

/-- All prefix products obey a two-at-a-time height bound, uniformly in
the size of the omitted set; in particular this reduces the exponent
of the cofactor search bound from powers of two to powers of three per
pair. The second branch replaces the exponential coefficient by a
quadratic polynomial whenever every factor exceeds the support size. -/
private def PairHeight225 (S : Finset ℕ) (β γ : ℕ) : Prop :=
  let K:=4*2^S.card*β*γ
  let Q:=(2*S.card*(S.card-1)+8*S.card+3)*β*γ
  (∀ U:Finset ℕ,U⊆S →
    if (S\U).card%2=0 then
      K*pProd174 S^2≤(K*pProd174 U^2)^(3^((S\U).card/2))
    else pProd174 S≤(K*pProd174 U^2)^(3^((S\U).card/2))) ∧
  ((∀ v∈S,S.card≤v) → ∀ U:Finset ℕ,U⊆S →
    if (S\U).card%2=0 then
      Q*pProd174 S^2≤(Q*pProd174 U^2)^(3^((S\U).card/2))
    else pProd174 S≤(Q*pProd174 U^2)^(3^((S\U).card/2)))

theorem pair_height225 (S : Finset ℕ) (A β B D γ C : ℕ)
    (h : ∀ v∈S,2≤v) (hB : B<β) (hC : C<γ)
    (hPhi : A*pProd174 S=β*pMinus174 S+B)
    (hSig : γ*pPlus174 S=D*pProd174 S+C) :
    PairHeight225 S β γ := by
  dsimp only[PairHeight225]
  have hRules:=pair_rules221 S A β B D γ C h hB hC hPhi hSig
  have hγ:1≤γ:=by omega
  constructor
  · intro U hU
    let K:=4*2^S.card*β*γ
    have h1:1≤4*2^S.card:=by have H:0<(2:ℕ)^S.card:=pow_pos (by decide) _;omega
    have hK:β≤K:=by
      have H:=Nat.mul_le_mul_right β h1
      have I:=Nat.mul_le_mul_left (4*2^S.card*β) hγ
      dsimp[K];nlinarith only[H,I]
    exact pair_height_ind225 S A β B K h hB hK hPhi
      (next_pair_cap225 S A β B D γ C hRules) _ U hU rfl
  · intro hLarge U hU
    let Q:=(2*S.card*(S.card-1)+8*S.card+3)*β*γ
    have h1:1≤2*S.card*(S.card-1)+8*S.card+3:=by omega
    have hQ:β≤Q:=by
      have H:=Nat.mul_le_mul_right β h1
      have I:=Nat.mul_le_mul_left ((2*S.card*(S.card-1)+8*S.card+3)*β) hγ
      dsimp[Q];nlinarith only[H,I]
    exact pair_height_ind225 S A β B Q h hB hQ hPhi
      (next_pair_poly225 S A β B D γ C hRules hLarge) _ U hU rfl

/-- Each prefix contributes its shared dyadic factor to both moments.
An independent common divisor e of their initial coefficients is
retained as well. This gives a weighted pair cap, not just a uniform
worst-case bound. -/
private theorem dyadic_pair227 (S : Finset ℕ) (A β B D γ C e γ' : ℕ)
    (hRules : PairRules221 S A β B D γ C)
    (hOdd : ∀ v∈S, Odd v) (hLarge : ∀ v∈S,S.card≤v)
    (he : 0<e) (heβ : e∣β) (hγ : γ=e*γ')
    (U T : Finset ℕ) (x y : ℕ) (hU : U⊆S)
    (hXY : S\U=insert x (insert y T))
    (hxT : x∉T) (hyT : y∉T) (hx : 2≤x) (hxy : x<y)
    (hT : ∀ v∈T,y≤v) :
    2^U.card*x*y≤((2*S.card*(S.card-1)+8*S.card+3)*β*γ')*pProd174 U^2 := by
  obtain ⟨hL,_,_,hCap,_⟩:=hRules U T x y hU hXY hxT hyT hx hxy hT
  have hyS:y∈S := by
    have H:y∈S\U := by rw[hXY];simp
    exact (Finset.mem_sdiff.mp H).1
  have hTS:T⊆S := by
    intro v hv
    have H:v∈S\U := by rw[hXY]; simp[hv]
    exact (Finset.mem_sdiff.mp H).1
  have hCard:=Finset.card_le_card hTS
  have hC:=hCard.trans (hLarge y hyS)
  let a:=A*pProd174 U
  let b:=β*pMinus174 U
  let d:=D*pProd174 U
  let g:=γ*pPlus174 U
  let L:=b*d+g*a-2*b*g
  let w:=e*2^U.card
  change 0<L at hL
  have hCap':L*x*y<b*g*(2*T.card*(T.card-1)+8*T.card+3):=hCap hC
  have hF : 2^U.card ∣ pMinus174 U := by
    unfold pMinus174
    have J:=Finset.prod_dvd_prod_of_dvd (fun _=>2) (fun v:ℕ=>v-1)
      (fun v hv=>by have E:=Nat.odd_iff.mp (hOdd v (hU hv));omega)
    simpa only[Finset.prod_const] using J
  have hG : 2^U.card ∣ pPlus174 U := by
    unfold pPlus174
    have J:=Finset.prod_dvd_prod_of_dvd (fun _=>2) (fun v:ℕ=>v+1)
      (fun v hv=>by have E:=Nat.odd_iff.mp (hOdd v (hU hv));omega)
    simpa only[Finset.prod_const] using J
  have hwb : w∣b:=Nat.mul_dvd_mul heβ hF
  have hwg : w∣g:=Nat.mul_dvd_mul (show e∣γ by rw[hγ];exact dvd_mul_right _ _) hG
  have hwL:w∣L:=Nat.dvd_sub (dvd_add (dvd_mul_of_dvd_left hwb d) (dvd_mul_of_dvd_left hwg a))
    (by simpa only[mul_assoc] using (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hwb g) 2))
  have hwLe:w≤L:=Nat.le_of_dvd hL hwL
  have hK:2*T.card*(T.card-1)+8*T.card+3≤2*S.card*(S.card-1)+8*S.card+3:=by
    have H:=Nat.mul_le_mul (Nat.mul_le_mul_left 2 hCard) (Nat.sub_le_sub_right hCard 1)
    omega
  have hBG:b*g≤β*γ*pProd174 U^2:=by
    have H:=Nat.mul_le_mul_left (β*γ) (pm_square225 U)
    dsimp[b,g]
    nlinarith only[H]
  have hBound:e*(2^U.card*x*y)≤e*(((2*S.card*(S.card-1)+8*S.card+3)*β*γ')*pProd174 U^2):=by
    calc
      _=w*x*y:=by dsimp[w];ring
      _≤L*x*y:=Nat.mul_le_mul_right y (Nat.mul_le_mul_right x hwLe)
      _≤b*g*(2*T.card*(T.card-1)+8*T.card+3):=hCap'.le
      _≤(β*γ*pProd174 U^2)*(2*S.card*(S.card-1)+8*S.card+3):=Nat.mul_le_mul hBG hK
      _=_:=by rw[hγ];ring
  exact Nat.le_of_mul_le_mul_left hBound he

private def weight227 (K:ℕ) (U:Finset ℕ) : ℚ :=
  (K:ℚ)*(pProd174 U:ℚ)^2 / (2:ℚ)^(U.card+1)

private theorem weight_nonneg227 (K:ℕ) (U:Finset ℕ) : 0≤weight227 K U := by
  unfold weight227
  positivity

private theorem weighted_pair_step227 (K : ℕ) (U U' : Finset ℕ) (x y : ℕ)
    (hCard : U'.card=U.card+2)
    (hP : pProd174 U'=x*y*pProd174 U)
    (hPair : 2^U.card*x*y≤K*pProd174 U^2) :
    weight227 K U'≤(weight227 K U)^3 := by
  have hPairQ : (2:ℚ)^U.card*x*y≤(K:ℚ)*(pProd174 U:ℚ)^2 := by exact_mod_cast hPair
  let R : ℚ := (2:ℚ)^U.card
  have hR : 0<R:=by dsimp[R];positivity
  have hXY : (x:ℚ)*y≤(K:ℚ)*(pProd174 U:ℚ)^2/R := by
    apply (le_div_iff₀ hR).2
    simpa only [R,mul_assoc,mul_left_comm,mul_comm] using hPairQ
  have hSquare : ((x:ℚ)*y)^2≤((K:ℚ)*(pProd174 U:ℚ)^2/R)^2 :=
    pow_le_pow_left₀ (by positivity) hXY _
  have h1:=mul_le_mul_of_nonneg_left hSquare (show 0≤(K:ℚ)*(pProd174 U:ℚ)^2/(8*R) by positivity)
  have h2 : weight227 K U'=(K:ℚ)*(pProd174 U:ℚ)^2/(8*R)*((x:ℚ)*y)^2 := by
    unfold weight227
    rw[hCard,hP];push_cast
    rw[show U.card+2+1=U.card+3 by omega,pow_add]
    norm_num
    dsimp[R]
    ring
  have h3 : (weight227 K U)^3=(K:ℚ)*(pProd174 U:ℚ)^2/(8*R)*((K:ℚ)*(pProd174 U:ℚ)^2/R)^2 := by
    unfold weight227
    rw[pow_succ]
    dsimp[R]
    ring
  rw[h2,h3]
  exact h1

private theorem weighted_height_ind227 (S : Finset ℕ) (A β B K : ℕ)
    (h : ∀ v∈S,2≤v) (hB : B<β) (hK : β≤K)
    (hPhi : A*pProd174 S=β*pMinus174 S+B)
    (hStep : ∀ (U T : Finset ℕ) (x y : ℕ), U⊆S →
      S\U=insert x (insert y T) → x∉T → y∉T → 2≤x → x<y →
      (∀ v∈T,y≤v) → 2^U.card*x*y≤K*pProd174 U^2) :
    ∀ (n : ℕ) (U : Finset ℕ), U⊆S → (S\U).card=n →
      if n%2=0 then weight227 K S≤(weight227 K U)^(3^(n/2))
      else (pProd174 S:ℚ)≤(2:ℚ)^S.card*(weight227 K U)^(3^(n/2)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hU hN
    by_cases h0:n=0
    · have hEmpty : S\U=∅:=Finset.card_eq_zero.mp (hN.trans h0)
      have hUS : S⊆U:=Finset.sdiff_eq_empty_iff_subset.mp hEmpty
      have hEq : U=S:=Finset.Subset.antisymm hU hUS
      rw[h0,hEq]
      simp
    by_cases h1:n=1
    · obtain ⟨x,hx⟩:=Finset.card_eq_one.mp (hN.trans h1)
      have H:=last_single225 S A β B h hB hPhi U x hU hx
      have J:=Nat.mul_le_mul_right (pProd174 U^2) hK
      rw[h1]
      norm_num
      have hBnd : (pProd174 S:ℚ)≤(K:ℚ)*(pProd174 U:ℚ)^2:=by exact_mod_cast H.trans J
      have hCard : S.card=U.card+1:=by
        have E:=Finset.card_sdiff_of_subset hU
        rw[hN,h1] at E
        omega
      have hEq : (2:ℚ)^S.card*weight227 K U=(K:ℚ)*(pProd174 U:ℚ)^2 := by
        rw[hCard];unfold weight227
        have hNe:(2:ℚ)^(U.card+1)≠0:=by positivity
        field_simp
      rw[hEq]
      exact hBnd
    let V:=S\U
    have hV2:2≤V.card:=by dsimp[V];omega
    have hV:V.Nonempty:=Finset.card_pos.mp (by omega)
    let x:=V.min' hV
    have hxV:x∈V:=Finset.min'_mem _ _
    let W:=V.erase x
    have hWcard:W.card=V.card-1:=Finset.card_erase_of_mem hxV
    have hW:W.Nonempty:=Finset.card_pos.mp (by omega)
    let y:=W.min' hW
    have hyW:y∈W:=Finset.min'_mem _ _
    let T:=W.erase y
    have hyV:y∈V:=Finset.mem_of_mem_erase hyW
    have hxy:x<y:=lt_of_le_of_ne (Finset.min'_le _ _ hyV)
      (Ne.symm (Finset.ne_of_mem_erase hyW))
    have hxS:x∈S:=(Finset.mem_sdiff.mp hxV).1
    have hyS:y∈S:=(Finset.mem_sdiff.mp hyV).1
    have hxU:x∉U:=(Finset.mem_sdiff.mp hxV).2
    have hyU:y∉U:=(Finset.mem_sdiff.mp hyV).2
    have hxT:x∉T:=by
      intro hxT
      exact Finset.notMem_erase x V (Finset.mem_of_mem_erase hxT)
    have hyT:y∉T:=Finset.notMem_erase _ _
    have hT:∀ v∈T,y≤v:=fun v hv=>Finset.min'_le _ _ (Finset.mem_of_mem_erase hv)
    have hXY:S\U=insert x (insert y T):=by
      change V=insert x (insert y (W.erase y))
      rw[Finset.insert_erase hyW]
      exact (Finset.insert_erase hxV).symm
    let U':=insert x (insert y U)
    have hU':U'⊆S:=by
      intro v hv
      simp only [U',Finset.mem_insert] at hv
      rcases hv with rfl|rfl|hv
      · exact hxS
      · exact hyS
      · exact hU hv
    have hRem:S\U'=T:=by
      ext v
      simp only [U',T,W,V,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert]
      tauto
    have hTcard:T.card=n-2:=by
      change (W.erase y).card=n-2
      rw[Finset.card_erase_of_mem hyW,hWcard]
      change (S\U).card-1-1=n-2
      omega
    have hP:pProd174 U'=x*y*pProd174 U:=by
      have H:x∉insert y U:=by simp[hxy.ne,hxU]
      simp only[U',pProd174,Finset.prod_insert H,Finset.prod_insert hyU]
      ring
    have hPair:=hStep U T x y hU hXY hxT hyT (h x hxS) hxy hT
    have hCard:U'.card=U.card+2:=by
      have H:x∉insert y U:=by simp[hxy.ne,hxU]
      simp only[U',Finset.card_insert_of_notMem H,Finset.card_insert_of_notMem hyU]
    have hBase:=weighted_pair_step227 K U U' x y hCard hP hPair
    have hNC:(S\U').card=n-2:=by rw[hRem,hTcard]
    have hRec:=ih (n-2) (by omega) U' hU' hNC
    have hHalf:(n-2)/2+1=n/2:=by omega
    have hPower:3^(n/2)=3*3^((n-2)/2):=by rw[←hHalf,pow_succ];ring
    have hPow:=pow_le_pow_left₀ (weight_nonneg227 K U') hBase (3^((n-2)/2))
    rw[←pow_mul,←hPower] at hPow
    have hParity:(n-2)%2=n%2:=by omega
    rw[hParity] at hRec
    split_ifs at hRec ⊢ with hEven
    · exact hRec.trans hPow
    · exact hRec.trans (mul_le_mul_of_nonneg_left hPow (by positivity))


private def WeightedHeight227 (S:Finset ℕ) (β γ':ℕ) : Prop :=
  let K:=(2*S.card*(S.card-1)+8*S.card+3)*β*γ'
  ∀ U:Finset ℕ,U⊆S →
    if (S\U).card%2=0 then
      weight227 K S≤(weight227 K U)^(3^((S\U).card/2))
    else (pProd174 S:ℚ)≤(2:ℚ)^S.card*(weight227 K U)^(3^((S\U).card/2))

theorem weighted_height227 (S:Finset ℕ) (A β B D γ C e γ':ℕ)
    (h:∀ v∈S,2≤v) (hOdd:∀ v∈S,Odd v) (hLarge:∀ v∈S,S.card≤v)
    (hB:B<β) (hC:C<γ) (he:0<e) (heβ:e∣β) (hγ:γ=e*γ')
    (hPhi:A*pProd174 S=β*pMinus174 S+B)
    (hSig:γ*pPlus174 S=D*pProd174 S+C):
    WeightedHeight227 S β γ' := by
  dsimp only[WeightedHeight227]
  let K:=(2*S.card*(S.card-1)+8*S.card+3)*β*γ'
  have hγ' : 1≤γ':=by
    by_contra! h
    have h0:γ'=0:=by omega
    rw[h0,mul_zero] at hγ
    omega
  have h1 : 1≤2*S.card*(S.card-1)+8*S.card+3:=by omega
  have hK:β≤K:=by
    have H:=Nat.mul_le_mul_right β h1
    have I:=Nat.mul_le_mul_left ((2*S.card*(S.card-1)+8*S.card+3)*β) hγ'
    dsimp[K];nlinarith only[H,I]
  intro U hU
  exact weighted_height_ind227 S A β B K h hB hK hPhi
    (dyadic_pair227 S A β B D γ C e γ' (pair_rules221 S A β B D γ C h hB hC hPhi hSig) hOdd hLarge he heβ hγ) _ U hU rfl

private def content227 (r p q : ℕ) : ℕ := Nat.gcd (beta154 r p q) (gamma154 r p q)
private def gammaReduced227 (r p q : ℕ) : ℕ := gamma154 r p q / content227 r p q

private theorem content_base227 (r p q : ℕ) : r∣content227 r p q := by
  apply Nat.dvd_gcd
  · unfold beta154
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · unfold gamma154
    rw[pow_two]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _



private def dyadicCarrier225 (r:ℕ):ℕ:=r^4+4*r^2+7*r+6

/-- The dyadic support cap is derived here directly from the two
cofactor moment equations. No external classification is assumed. -/
theorem dyadic_cap225 {r p q m B:ℕ} (hr:Odd r) (hp:Odd p) (hq:Odd q)
    (hR:1 ≤ r) (hm:m ≠ 0) (hOdd:Odd m) (he:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hBM:B*(p*q)=carrier152 r)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    2^m.primeFactors.card ∣ dyadicCarrier225 r := by
  let k:=m.primeFactors.card
  let W:=p*q
  let D:=r^2+r+1
  let C:=dyadicCarrier225 r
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
    dsimp[D,C,dyadicCarrier225,sigmaCarrier154,carrier152]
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


theorem cofactor_above225 {r p q m B : ℕ}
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



private theorem pow_dominates225 {r:ℕ} (hr:64≤r) : 4*r^4<2^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have H1:=Nat.mul_le_mul_right (r^3) (show 16≤r by omega)
    have H2:=Nat.mul_le_mul_right (r^2) (show 16≤r by omega)
    have H3:=Nat.mul_le_mul_right r (show 16≤r by omega)
    have hPoly:(r+1)^4<2*r^4:=by
      nlinarith only[H1,H2,H3,show 16≤r by omega]
    calc
      4*(r+1)^4 < 4*(2*r^4):=Nat.mul_lt_mul_of_pos_left hPoly (by decide)
      _=2*(4*r^4):=by ring
      _<2*2^r:=Nat.mul_lt_mul_of_pos_left ih (by decide)
      _=2^(r+1):=by rw[pow_succ];ring

private theorem cardinal_lt225 {r k:ℕ} (hr:4096≤r)
    (hD:2^k∣dyadicCarrier225 r):k<r:=by
  have hC0:0<dyadicCarrier225 r:=by unfold dyadicCarrier225;omega
  have hC:dyadicCarrier225 r<4*r^4:=by
    have H1:=Nat.mul_le_mul_right r hr
    have H2:=Nat.mul_le_mul_right (r^2) hr
    have H3:=Nat.mul_le_mul_right (r^3) hr
    unfold dyadicCarrier225
    nlinarith only[H1,H2,H3,hr]
  have hPow:= (Nat.le_of_dvd hC0 hD).trans_lt (hC.trans (pow_dominates225 (by omega)))
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hPow

/-- In the actual two-square sector the polynomial pair cap always
applies: every cofactor prime exceeds r, whereas its support has
strictly fewer than r elements. The support and dyadic carrier
arguments are rederived from prior R93 and R96, respectively. -/
private theorem polynomial_available225 {u r p q m B:ℕ}
    (hu:Odd u) (hr:r.Prime) (hp:p.Prime) (hq:q.Prime)
    (hR:4096≤r) (hrp:r<p) (hpq:p<q)
    (hm:m≠0) (he:∀ t∈m.primeFactors,m.factorization t=1)
    (hU:u=p^2*q^2*m) (hBr:B<r) (hBM:B*(p*q)=carrier152 r)
    (hPhi:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hSig:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r) :
    ∀ v∈m.primeFactors,m.primeFactors.card≤v := by
  have hmD:m∣u:=by rw[hU];exact dvd_mul_left _ _
  have hmOdd:Odd m:=hu.of_dvd_nat hmD
  have hDy:=dyadic_cap225 (hr.odd_of_ne_two (by omega))
    (hp.odd_of_ne_two (by omega)) (hq.odd_of_ne_two (by omega)) (by omega)
    hm hmOdd he hBM hPhi hSig
  have hCard:=cardinal_lt225 hR hDy
  have hAbove:=cofactor_above225 hR hrp hpq hm hBr he hPhi
  intro v hv
  exact (hCard.trans (hAbove v hv)).le

/-- Every tail of size at least two satisfies the quadratic determinant certificate. -/
theorem reconstruct176 {u r s p q m:ℕ}(hu:Odd u)(hr:r.Prime)(hs:s.Prime)(hrs:r≠s)
    (hp:p.Prime)(hq:q.Prime)(hrp:r < p)(hpq:p < q)(hR:4096≤r)
    (hm:1 < m)(he:∀ t∈m.primeFactors,m.factorization t=1)
    (hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m)
    (hab:u+6=r^2*s)(hPhi:(u+6).totient=u.totient+12)(hSig:σ 1 (u+6)=σ 1 u+4):
    ∃ B:ℕ,0 < B ∧ B < r ∧ B*(p*q)=carrier152 r ∧
      QuadRules176 m.primeFactors ((r-1)*(p*q)) (beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (gamma154 r p q) (sigmaCarrier154 r) ∧
      PairRules221 m.primeFactors ((r-1)*(p*q)) (beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (gamma154 r p q) (sigmaCarrier154 r) ∧
      PairHeight225 m.primeFactors (beta154 r p q) (gamma154 r p q) ∧
      (∀ v∈m.primeFactors,m.primeFactors.card≤v) ∧
      WeightedHeight227 m.primeFactors (beta154 r p q) (gammaReduced227 r p q) ∧
      r∣content227 r p q := by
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
  have hLarge:=polynomial_available225 hu hr hp hq hR hrp hpq hm0 he hU hBr hBM hP hS
  have hmD:m∣u:=by rw[hU];exact dvd_mul_left _ _
  have hmOdd:Odd m:=hu.of_dvd_nat hmD
  have hOdd:∀ v∈m.primeFactors,Odd v:=fun v hv=>hmOdd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hv)
  have hContent:0<content227 r p q:=Nat.gcd_pos_of_pos_left _ (hr.pos.trans_le hβr)
  have hGamma : gamma154 r p q=content227 r p q*gammaReduced227 r p q:=by
    unfold gammaReduced227 content227
    rw[Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have hBeta : content227 r p q∣beta154 r p q:=Nat.gcd_dvd_left _ _
  have hContentBase:r∣content227 r p q:=content_base227 r p q
  exact ⟨B,hB,hBr,hBM,quad_rules176 _ _ _ _ _ _ _ hTwo hB (hBr.trans_le hβr) (sigmaCarrier_bound156 hR).1 hCγ hPhiEq hSigmaEq,
    pair_rules221 _ _ _ _ _ _ _ hTwo (hBr.trans_le hβr) hCγ hPhiEq hSigmaEq,
    pair_height225 _ _ _ _ _ _ _ hTwo (hBr.trans_le hβr) hCγ hPhiEq hSigmaEq,
    hLarge,weighted_height227 _ _ _ _ _ _ _ (content227 r p q) (gammaReduced227 r p q)
      hTwo hOdd hLarge (hBr.trans_le hβr) hCγ hContent hBeta hGamma hPhiEq hSigmaEq,hContentBase⟩

end Pair78
namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R94
open scoped BigOperators ArithmeticFunction.sigma
open ArithmeticFunction

private def QuadSector176 (u r j d:ℕ):Prop :=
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
    ¬QuadSector176 u r j d → False

def H2 : Prop :=
  ∀ u r s j d : ℕ, Odd u → 1 < u →
    r.Prime → s.Prime → r≠s → r%4=3 → s%8=3 →
    1≤j → d%4=1 → u+6=r^(2*j)*s^d →
    (u+6).totient=u.totient+12 → σ 1 (u+6)=σ 1 u+4 →
    3≤(u.primeFactors.filter fun q=>Odd (u.factorization q)).card →
    QuadSector176 u r j d →
    (∃ p q m B:ℕ,p.Prime ∧ q.Prime ∧ r < p ∧ p < q ∧ 1 < m ∧
      p.Coprime m ∧ q.Coprime m ∧ u=p^2*q^2*m ∧
      (∀ t∈m.primeFactors,m.factorization t=1) ∧
      0 < B ∧ B < r ∧ B*(p*q)=Pair78.carrier152 r ∧
      Pair78.QuadRules176 m.primeFactors ((r-1)*(p*q)) (Pair78.beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (Pair78.gamma154 r p q) (Pair78.sigmaCarrier154 r) ∧
      Pair78.PairRules221 m.primeFactors ((r-1)*(p*q)) (Pair78.beta154 r p q) B
        ((r^2+r+1)*(p*q)^2) (Pair78.gamma154 r p q) (Pair78.sigmaCarrier154 r) ∧
      Pair78.PairHeight225 m.primeFactors (Pair78.beta154 r p q) (Pair78.gamma154 r p q) ∧
      (∀ v∈m.primeFactors,m.primeFactors.card≤v) ∧
      Pair78.WeightedHeight227 m.primeFactors (Pair78.beta154 r p q) (Pair78.gammaReduced227 r p q) ∧
      r∣Pair78.content227 r p q) → False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1.H2 := by
  intro outside inside u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc
  by_cases h:QuadSector176 u r j d
  · have H:=h
    obtain ⟨hj1,hd1,hR,p,q,m,hp,hq,hrp,hpq,hm0,hcp,hcq,hU,he⟩:=H
    have hCard:=Pair78.cofactor_card156 hp.pos hq.pos hm0 hU hc
    have hm8:=Pair78.cofactor_size158 hm0 he hCard
    have hm:1 < m:=by omega
    have hab':u+6=r^2*s:=by simpa[hj1,hd1] using hab
    obtain ⟨B,hB,hBr,hBM,hRules,hPair,hHeight,hLarge,hWeighted,hContent⟩:=Pair78.reconstruct176 hu hr hs hrs hp hq hrp hpq hR hm he hcp hcq hU hab' hphi hsig
    exact inside u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc h
      ⟨p,q,m,B,hp,hq,hrp,hpq,hm,hcp,hcq,hU,he,hB,hBr,hBM,hRules,hPair,hHeight,hLarge,hWeighted,hContent⟩
  · exact outside u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc h

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R94
