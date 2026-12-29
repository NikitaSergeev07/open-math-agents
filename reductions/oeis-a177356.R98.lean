import OMAStatements.S_oeis_a177356
/-! R173: arbitrary eventually stable modulus alignment, external-prime residue families, and exact new certified prime bases through 23. The residual full-fiber and slice conditions remain open. -/
namespace ExactMod165

private def powmod (b n m : ℕ) : ℕ → ℕ
  | 0 => 1%m
  | f+1 =>
    let x := powmod b (n/2) m f
    (x*x*b^(n%2))%m

theorem powmod_eq (b n m f : ℕ) (h : n<2^f) : powmod b n m f = b^n%m := by
  induction f generalizing n with
  | zero =>
    have E:n=0:=by simpa using h
    subst n
    simp[powmod]
  | succ f ih =>
    rw [powmod,ih (n/2) (by rw[pow_succ] at h;omega)]
    have A : (b^(n/2)%m : ℕ) ≡ b^(n/2) [MOD m] := by simp [Nat.ModEq]
    have B := (A.mul A).mul (Nat.ModEq.refl (b^(n%2)))
    rw [←pow_add,←pow_add,show n/2+n/2+n%2=n by omega] at B
    exact B

end ExactMod165


/-! Exact prime-base block fibers and image size for A177356. The
relaxed reverse-history count in Henry He, aiXiv:2612.11432 (27 December
2026), is binary and asymptotic. The earlier finite geometric-deficit
classification is preserved; here the exact image size floor(H/b)
holds for every prime b and H>b except b=2,H=4; the exact piecewise image count is also proved for every shorter window with positive starting modulus. A single singular layer
and explicit missing endpoints yield this formula without an exponential
threshold. For composite bases the image has at most floor(H/b) states.
The remaining conjecture is reduced to sparse finite checkpoints and an
explicit aligned exceptional branch. New: for arbitrary b>1 and h>0
at H=b^(h+1)K with K≥h, the image of the earlier b-multiples is exactly
the K lifts of every weighted word residue. This is an actual forward
saturation theorem, not just a relaxed congruence; when h is divisible
by b, it gives the exact longer window image for prime b. Related
binary work by Henry He aiXiv:2612.06491 and 2612.11432 establishes
sparse relaxed reverse residues and multiplicity bounds; we make no
priority claim for those results. Other project weighted word
reductions #240471 and #304935 address different return/coalescence
questions. The present extension gives constructive (b−1) to b
multiplicity factors per word, total deficit ceil(h/b), and all deficits
at genuinely aligned layers confined to the highest grid lift. A reverse
margin lemma supplies all interior histories; every earlier digit slice
except the last covers the whole image. Related binary word alignment
#400875 (@Jinxboy) concerns equal/complementary blocks and unit returns,
not this all-base finite reverse-lift identity. R161 proves exact
maximal-suffix/geometric-gap obstructions, the computable count h/b
of missing words independent of K, and common-layer return of all
deficient endpoints to a bounded explicit cohort at arbitrarily late
rounded checkpoints, including the unique all-maximal word at h=b
and its single geometric endpoint, and the explicit binary seed 4N
at 2^(N+1)+N. Batch #401569 contains two finite binary
certificates, not this general reverse criterion. No universal
termination claim. R163 constructs four cofinal binary/ternary checkpoint families
with their unique exceptional endpoint closed by an explicit finite itinerary;
the remaining slice and full-fiber obligations are not claimed. R165
gives a reusable two-digit terminal criterion, kernel-reducible bounded
modular exponentiation, and four new cofinal base-five and base-seven
families (two grid-aligned and two prime-geometric). No assumption of the
general conjecture is used in their exception termination. R167 proves a
base-uniform fixed two-digit seed criterion with automatic cofinal growth,
propagates the seed identity along a power period while preserving arbitrary
admissible alignment, and constructs the finite certificate entirely from
modular residues. Six new cofinal classes include aligned grids for
composite bases 6,8,9,10, and aligned and prime-geometric classes for 11.
Their exceptional endpoints are unconditionally proved to hit zero;
selected slice/full-fiber termination remains open. -/
namespace PrimeBlock153

private def geo (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => b*(geo b h+1)

private theorem geo_ge (b h : ℕ) (hb : 2 ≤ b) : h ≤ geo b h := by
  induction h with
  | zero => simp [geo]
  | succ h ih =>
    rw [geo]
    have E:=Nat.mul_le_mul_right (geo b h+1) (show 1≤b by omega)
    omega

private def digits (b H t : ℕ) : Finset ℕ :=
  (Finset.range b).filter (fun d => b ∣ t+H*d)

private def pre (b H t : ℕ) : ℕ → Finset ℕ
  | 0 => {t}
  | h+1 => (digits b H t).biUnion (fun d => pre b (H-1) ((t+H*d)/b) h)

private theorem mem_digits {b H t d : ℕ} : d∈digits b H t ↔ d<b ∧ b∣t+H*d := by
  simp [digits]

private theorem digit_step {b H t d : ℕ} (hd : d∈digits b H t) :
    b*((t+H*d)/b)=t+H*d := by
  rw [mul_comm]; exact Nat.div_mul_cancel (mem_digits.mp hd).2

private theorem geo_mono (b i h:ℕ) (hb:2≤b) (hi:i≤h) :
    geo b i+(h-i)≤geo b h := by
  induction h with
  | zero=>
    have E:i=0:=by omega
    simp[E,geo]
  | succ h ih=>
    by_cases E:i=h+1
    · simp[E]
    · have L:=ih (by omega)
      have M:=Nat.mul_le_mul_right (geo b h+1) (show 1≤b by omega)
      rw[geo]
      omega

private def Good (b H t h:ℕ):Prop :=
  geo b h<H ∧ t<H ∧ ∀ j,0<j→j≤h→t+geo b j≠H

private theorem good_of_safe (b H t h:ℕ) (hb:2≤b)
    (ht:t+geo b h<H):Good b H t h := by
  refine ⟨by omega,by omega,?_⟩
  intro j hj hjh
  have E:=geo_mono b j h hb hjh
  omega

private theorem next_good (b H t h d : ℕ) (hb : 2≤b)
    (ht : Good b H t (h+1)) (hd : d∈digits b H t) :
    Good b (H-1) ((t+H*d)/b) h := by
  obtain ⟨hSize,hT,hExc⟩:=ht
  let q:=(t+H*d)/b
  have E:b*q=t+H*d:=digit_step hd
  have hdlt:d<b:=(mem_digits.mp hd).1
  have hH:0<H:=by omega
  have H1:H-1+1=H:=by omega
  have hQ:q<H:=by
    have L:=Nat.mul_le_mul_left H (show d+1≤b by omega)
    rw[Nat.mul_add,Nat.mul_one,mul_comm H b] at L
    exact Nat.lt_of_mul_lt_mul_left (by omega:b*q<b*H)
  have hNo:∀ k≤h,q+geo b k≠H-1:=by
    intro k hk hEq
    have g:=geo_mono b (k+1) (h+1) hb (by omega)
    have hG:geo b (k+1)<H:=by omega
    have F: t+geo b (k+1)+H*d=b*H:=by
      rw[geo]
      nlinarith only[E,congrArg (fun x:ℕ=>b*x) hEq,
        congrArg (fun x:ℕ=>b*x) H1]
    have hMax:d+1=b:=by
      by_contra! h
      have L:=Nat.mul_le_mul_left H (show d+2≤b by omega)
      rw[Nat.mul_add,mul_comm H b] at L
      omega
    have L:=congrArg (fun z:ℕ=>H*z) hMax
    rw[Nat.mul_add,Nat.mul_one,mul_comm H b] at L
    exact hExc (k+1) (by omega) (by omega) (by omega)
  have hSize':geo b h < H-1:=by
    have G:=geo_mono b h (h+1) hb (by omega)
    omega
  have hQ':q<H-1:=by
    have N:=hNo 0 (by omega)
    simp only[geo,add_zero] at N
    omega
  exact ⟨hSize',hQ',fun j _ hj=>hNo j hj⟩

open OMA.S_oeis_a177356 (rumorSeq)

private theorem state_bound (b M x h : ℕ) (hM : 0<M) (hx:x<M) :
    rumorSeq b M x h<M+h := by
  cases h with
  | zero => simpa [rumorSeq] using hx
  | succ h =>
    rw [rumorSeq]
    have E:=Nat.mod_lt (b*rumorSeq b M x h) (show 0<h+1+M by omega)
    omega

/-- All short reverse words are actual histories in the safe terminal box.
This identifies the recursively enumerated seed set with actual preimages. -/
theorem mem_pre (b H t h x : ℕ) (hb:2≤b) (ht:Good b H t h) :
    x∈pre b H t h ↔ x < H-h ∧ rumorSeq b (H-h) x h=t := by
  induction h generalizing H t x with
  | zero => have hT:=ht.2.1; simp [pre,rumorSeq,geo] at *; omega
  | succ h ih =>
    have hSize:=ht.1
    have hT:=ht.2.1
    have hh:h+1<H:=by have E:=geo_ge b (h+1) hb; omega
    have Hsub:(H-1)-h=H-(h+1):=by omega
    have Mpos:0<H-(h+1):=by omega
    have Hsum:h+1+(H-(h+1))=H:=by omega
    constructor
    · intro hx
      rw [pre,Finset.mem_biUnion] at hx
      obtain ⟨d,hd,hx⟩:=hx
      have hs:=next_good b H t h d hb ht hd
      obtain ⟨hX,hState⟩:=(ih (H-1) ((t+H*d)/b) x hs).mp hx
      rw [Hsub] at hX hState
      refine ⟨hX,?_⟩
      rw [rumorSeq,Hsum,hState,digit_step hd,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega:t<H)]
    · rintro ⟨hx,hEq⟩
      let q:=rumorSeq b (H-(h+1)) x h
      let d:=b*q/H
      have hq:q<H:=by
        have E:=state_bound b (H-(h+1)) x h Mpos hx
        dsimp[q];omega
      rw [rumorSeq,Hsum] at hEq
      change b*q%H=t at hEq
      have E:b*q=t+H*d:=by
        have E:=Nat.mod_add_div (b*q) H
        dsimp[d];omega
      have hd:d∈digits b H t:=by
        apply mem_digits.mpr
        refine ⟨?_,⟨q,E.symm⟩⟩
        by_contra! D
        have L:=Nat.mul_le_mul_left H D
        have J:=Nat.mul_lt_mul_of_pos_left hq (by omega:0<b)
        rw [mul_comm H b] at L
        omega
      have hQ:(t+H*d)/b=q:=by rw [←E,Nat.mul_div_cancel_left _ (by omega:0<b)]
      rw [pre,Finset.mem_biUnion]
      refine ⟨d,hd,(ih (H-1) ((t+H*d)/b) x (next_good b H t h d hb ht hd)).mpr ?_⟩
      rw [Hsub,hQ]
      exact ⟨hx,rfl⟩

private theorem pre_card_step (b H t h : ℕ) (hb:2≤b)
    (ht:Good b H t (h+1)) :
    (pre b H t (h+1)).card =
      ∑ d∈digits b H t,(pre b (H-1) ((t+H*d)/b) h).card := by
  rw [pre]
  apply Finset.card_biUnion
  intro d hd e he hne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hd' : d∈digits b H t:=hd
  have he' : e∈digits b H t:=he
  have X:=(mem_pre b (H-1) ((t+H*d)/b) h x hb
    (next_good b H t h d hb ht hd')).mp hx
  have Y:=(mem_pre b (H-1) ((t+H*e)/b) h x hb
    (next_good b H t h e hb ht he')).mp hy
  have eq: (t+H*d)/b=(t+H*e)/b:=X.2.symm.trans Y.2
  have D:=digit_step hd'
  have E:=digit_step he'
  have hT:=ht.2.1
  have L:H*d=H*e:=by nlinarith only[D,E,congrArg (fun z:ℕ=>b*z) eq]
  exact hne (Nat.eq_of_mul_eq_mul_left (by omega:H>0) L)

private theorem digits_unique (b H t : ℕ) (hb:2≤b)
    (hC: b.Coprime H) :
    ∃ d:ℕ,d<b ∧ digits b H t={d} := by
  let f : Fin b→Fin b:=fun d=>⟨(t+H*(d:ℕ))%b,Nat.mod_lt _ (by omega)⟩
  have inj:Function.Injective f:=by
    intro x y heq
    have E:t+H*(x:ℕ) ≡ t+H*(y:ℕ) [MOD b]:=congrArg Fin.val heq
    have L:=Nat.ModEq.add_left_cancel (Nat.ModEq.refl t) E
    have M:=Nat.ModEq.cancel_left_of_coprime hC L
    exact Fin.ext (M.eq_of_lt_of_lt x.isLt y.isLt)
  obtain ⟨d,hd⟩:=Finite.surjective_of_injective inj ⟨0,by omega⟩
  have hD:b∣t+H*(d:ℕ):=Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val hd)
  refine ⟨d,d.isLt,?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨hel,hed⟩:=mem_digits.mp he
    have fE:f ⟨e,hel⟩=f d:=by
      apply Fin.ext
      change (t+H*e)%b=(t+H*(d:ℕ))%b
      rw [Nat.mod_eq_zero_of_dvd hed,Nat.mod_eq_zero_of_dvd hD]
    have eq:=congrArg Fin.val (inj fE)
    simpa using eq
  · intro he
    have eq:e=(d:ℕ):=Finset.mem_singleton.mp he
    subst e
    exact mem_digits.mpr ⟨d.isLt,hD⟩

private theorem digits_singular (b H t : ℕ) (hD:b∣H) :
    digits b H t=if b∣t then Finset.range b else ∅ := by
  ext d
  by_cases ht:b∣t
  · simp [ht,mem_digits,(Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hD d)).mp ht]
  · have E:¬b∣t+H*d:=fun h=>ht ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hD d)).mpr h)
    simp [ht, mem_digits,E]

private theorem digits_zero (b H:ℕ) (hb:2≤b) (hC:b.Coprime H):
    digits b H 0={0} := by
  obtain ⟨d,hd,hEq⟩:=digits_unique b H 0 hb hC
  have H0:0∈digits b H 0:=by simp [mem_digits];omega
  rw [hEq] at H0
  have E:0=d:=Finset.mem_singleton.mp H0
  simpa [←E] using hEq

/-- A window without a singular modulus has exactly one predecessor. -/
theorem nonsingular_card (b H t h:ℕ) (hb:2≤b)
    (ht:Good b H t h) (hC:∀ i<h,b.Coprime (H-i)):
    (pre b H t h).card=1 := by
  induction h generalizing H t with
  | zero => simp [pre]
  | succ h ih =>
    have C:b.Coprime H:=by simpa using hC 0 (by omega)
    obtain ⟨d,hd,hEq⟩:=digits_unique b H t hb C
    have hd':d∈digits b H t:=by rw [hEq];simp
    rw [pre_card_step b H t h hb ht,hEq,Finset.sum_singleton]
    apply ih (H-1) ((t+H*d)/b) (next_good b H t h d hb ht hd')
    intro i hi
    have E:(H-1)-i=H-(i+1):=by omega
    rw [E]
    exact hC (i+1) (by omega)


/-- Exactly one singular modulus in a safe reverse window gives zero
or b actual predecessor seeds. At terminal zero all b seeds exist. -/
theorem single_singular_card (b H t h j : ℕ) (hb:2≤b)
    (ht:Good b H t h) (hj:j<h) (hD:b∣H-j)
    (hC:∀ i<h,i≠j→b.Coprime (H-i)):
    ((pre b H t h).card=0 ∨ (pre b H t h).card=b) ∧
      (t=0→(pre b H t h).card=b) := by
  induction h generalizing H t j with
  | zero => omega
  | succ h ih =>
    rw [pre_card_step b H t h hb ht]
    by_cases hz:j=0
    · subst j
      simp only [Nat.sub_zero] at hD
      have tailC:∀ i<h,b.Coprime ((H-1)-i):=by
        intro i hi
        rw[show (H-1)-i=H-(i+1) by omega]
        exact hC (i+1) (by omega) (by omega)
      have each:∀ d∈digits b H t,(pre b (H-1) ((t+H*d)/b) h).card=1:=by
        intro d hd
        exact nonsingular_card b (H-1) ((t+H*d)/b) h hb (next_good b H t h d hb ht hd) tailC
      have S:(∑ d∈digits b H t,(pre b (H-1) ((t+H*d)/b) h).card)=(digits b H t).card:=by
        calc
          _=∑ d∈digits b H t,(1:ℕ):=Finset.sum_congr rfl each
          _=_:=by simp
      rw[S,digits_singular b H t hD]
      by_cases hT:b∣t
      · simp[hT]
      · simp[hT]
        intro e
        subst t
        exact False.elim (hT (dvd_zero _))
    · have C:b.Coprime H:=by simpa using hC 0 (by omega) (by omega)
      obtain ⟨d,hd,hEq⟩:=digits_unique b H t hb C
      have hd':d∈digits b H t:=by rw[hEq];simp
      have hStep:=next_good b H t h d hb ht hd'
      rw[hEq,Finset.sum_singleton]
      have hD':b∣(H-1)-(j-1):=by rwa[show (H-1)-(j-1)=H-j by omega]
      have hC':∀ i<h,i≠j-1→b.Coprime ((H-1)-i):=by
        intro i hi hne
        rw[show (H-1)-i=H-(i+1) by omega]
        exact hC (i+1) (by omega) (by omega)
      obtain ⟨hCount,hZero⟩:=ih (H-1) ((t+H*d)/b) (j-1) hStep (by omega) hD' hC'
      refine ⟨hCount,?_⟩
      intro hT
      subst t
      have E:=digits_zero b H hb C
      rw [E] at hd'
      have h0:d=0:=Finset.mem_singleton.mp hd'
      apply hZero
      simp [h0]

private theorem prime_block_singular (b H:ℕ) (hp:b.Prime) (hH:b≤H) :
    b∣H-H%b ∧ ∀ i<b,i≠H%b→b.Coprime (H-i) := by
  have hb:=hp.two_le
  have hMod:H%b<b:=Nat.mod_lt _ (by omega)
  have D:=Nat.mod_add_div H b
  refine ⟨⟨H/b,by omega⟩,?_⟩
  intro i hi hne
  apply hp.coprime_iff_not_dvd.mpr
  intro hDv
  have E:(H-i)+i=H:=by omega
  have F:H%b=i:=by
    rw[←E,Nat.add_mod,Nat.mod_eq_zero_of_dvd hDv,Nat.mod_eq_of_lt hi,zero_add,Nat.mod_eq_of_lt hi]
  exact hne F.symm

/-- For a prime base b, every safe window of b consecutive moduli has
either zero or exactly b predecessor seeds. In particular zero has b
distinct predecessors, not only the trivial seed. -/
theorem prime_block_card (b H t:ℕ) (hp:b.Prime) (ht:Good b H t b) :
    ((pre b H t b).card=0 ∨ (pre b H t b).card=b) ∧
    (t=0→(pre b H t b).card=b) := by
  have hb:=hp.two_le
  have hSize:=ht.1
  have hH:b≤H:=by have E:=geo_ge b b hb;omega
  obtain ⟨hD,hC⟩:=prime_block_singular b H hp hH
  exact single_singular_card b H t b (H%b) hb ht (Nat.mod_lt _ (by omega)) hD hC

private theorem zero_state (b M h:ℕ):rumorSeq b M 0 h=0:=by
  induction h with
  | zero=>rfl
  | succ h ih=>simp[rumorSeq,ih]

/-- At least b-1 nonzero seeds hit zero in one prime-base block;
indeed their number is exactly b-1. -/
theorem prime_block_nonzero_card (b H:ℕ) (hp:b.Prime) (hH:geo b b<H):
    ((pre b H 0 b).erase 0).card=b-1 := by
  have hb:=hp.two_le
  have hP:0∈pre b H 0 b:=(mem_pre b H 0 b 0 hb (good_of_safe b H 0 b hb (by omega))).mpr
    ⟨by have E:=geo_ge b b hb;omega,zero_state b (H-b) b⟩
  have hCard: (pre b H 0 b).card=b:=(prime_block_card b H 0 hp (good_of_safe b H 0 b hb (by omega))).2 rfl
  rw [Finset.card_erase_of_mem hP,hCard]

/-- Exact seed set, in forward coordinates, for a safe prime-base block. -/
theorem prime_forward_card (b H t:ℕ) (hp:b.Prime) (ht:Good b H t b):
    let S:Finset ℕ:=(Finset.range (H-b)).filter
       (fun x=>rumorSeq b (H-b) x b=t)
    (S.card=0 ∨ S.card=b) ∧ (t=0→S.card=b) := by
  dsimp only
  have E:((Finset.range (H-b)).filter (fun x=>rumorSeq b (H-b) x b=t))=pre b H t b:=by
    ext x
    simp only[Finset.mem_filter,Finset.mem_range]
    exact (mem_pre b H t b x hp.two_le ht).symm
  rw[E]
  exact prime_block_card b H t hp ht


private def actual (b H t h:ℕ):Finset ℕ :=
  (Finset.range (H-h)).filter (fun x=>rumorSeq b (H-h) x h=t)

private theorem actual_eq_pre (b H t h:ℕ) (hb:2≤b) (ht:Good b H t h):
    actual b H t h=pre b H t h:=by
  ext x
  simp only [actual,Finset.mem_filter,Finset.mem_range]
  exact (mem_pre b H t h x hb ht).symm

private theorem actual_step_set (b H t h:ℕ) (hb:2≤b)
    (ht:t<H) (hh:h+1<H):
    actual b H t (h+1) =
      (digits b H t).biUnion (fun d=>
        if (t+H*d)/b<H-1 then actual b (H-1) ((t+H*d)/b) h else ∅) := by
  ext x
  have Hsub:(H-1)-h=H-(h+1):=by omega
  have Mpos:0<H-(h+1):=by omega
  have Hsum:h+1+(H-(h+1))=H:=by omega
  simp only[actual,Finset.mem_filter,Finset.mem_range,Finset.mem_biUnion]
  constructor
  · rintro ⟨hx,hEq⟩
    let q:=rumorSeq b (H-(h+1)) x h
    let d:=b*q/H
    have hq:q<H-1:=by
      have E:=state_bound b (H-(h+1)) x h Mpos hx
      dsimp[q];omega
    rw[rumorSeq,Hsum] at hEq
    change b*q%H=t at hEq
    have E:b*q=t+H*d:=by
      have E:=Nat.mod_add_div (b*q) H
      dsimp[d];omega
    have hd:d∈digits b H t:=by
      apply mem_digits.mpr
      refine ⟨?_,⟨q,E.symm⟩⟩
      by_contra! D
      have L:=Nat.mul_le_mul_left H D
      have J:=Nat.mul_lt_mul_of_pos_left (show q<H by omega) (by omega:0<b)
      rw[mul_comm H b] at L
      omega
    have hQ:(t+H*d)/b=q:=by rw[←E,Nat.mul_div_cancel_left _ (by omega:0<b)]
    refine ⟨d,hd,?_⟩
    rw[hQ,if_pos hq,Hsub]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx,rfl⟩
  · rintro ⟨d,hd,hx⟩
    split at hx
    · obtain ⟨hx,hState⟩:=Finset.mem_filter.mp hx
      have hx':x<H-(h+1):=by rw[←Hsub];exact Finset.mem_range.mp hx
      rw[Hsub] at hState
      refine ⟨hx',?_⟩
      rw[rumorSeq,Hsum,hState,digit_step hd,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
    · simp at hx

private theorem actual_card_step (b H t h:ℕ) (hb:2≤b) (ht:t<H) (hh:h+1<H):
    (actual b H t (h+1)).card =
      ∑ d∈digits b H t,(if (t+H*d)/b<H-1 then
        (actual b (H-1) ((t+H*d)/b) h).card else 0) := by
  rw[actual_step_set b H t h hb ht hh]
  have C:(↑(digits b H t):Set ℕ).PairwiseDisjoint
      (fun d=> if (t+H*d)/b<H-1 then actual b (H-1) ((t+H*d)/b) h else ∅):=by
    intro d hd e he hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    change x∈(if (t+H*d)/b<H-1 then actual b (H-1) ((t+H*d)/b) h else ∅) at hx
    change x∈(if (t+H*e)/b<H-1 then actual b (H-1) ((t+H*e)/b) h else ∅) at hy
    split at hx
    · split at hy
      · have X:=(Finset.mem_filter.mp hx).2
        have Y:=(Finset.mem_filter.mp hy).2
        have eq: (t+H*d)/b=(t+H*e)/b:=X.symm.trans Y
        have D:=digit_step (show d∈digits b H t from hd)
        have E:=digit_step (show e∈digits b H t from he)
        have L:H*d=H*e:=by nlinarith only[D,E,congrArg (fun z:ℕ=>b*z) eq]
        exact hne (Nat.eq_of_mul_eq_mul_left (by omega:H>0) L)
      · simp at hy
    · simp at hx
  rw[Finset.card_biUnion C]
  apply Finset.sum_congr rfl
  intro d hd
  split <;> simp_all

private theorem max_exception (b H t j:ℕ) (hb:2≤b) (hj:0<j)
    (hEq:t+geo b j=H):
    b-1∈digits b H t ∧
    (t+H*(b-1))/b+geo b (j-1)=H-1 := by
  have E:geo b j=b*(geo b (j-1)+1):=by
    conv_lhs=>rw[show j=j-1+1 by omega,geo]
  have hH:0<H:=by
    have F:=geo_ge b j hb
    omega
  have L:b-1+1=b:=by omega
  have K:H-1+1=H:=by omega
  have hId:t+H*(b-1)=b*(H-1-geo b (j-1)):=by
    have P:geo b (j-1)+1≤H:=by
      have F:=Nat.mul_le_mul_right (geo b (j-1)+1) (show 1≤b by omega)
      omega
    have Q:H-1-geo b (j-1)+geo b (j-1)+1=H:=by omega
    nlinarith only[hEq,E,congrArg (fun z:ℕ=>H*z) L,
      congrArg (fun z:ℕ=>b*z) Q]
  refine ⟨mem_digits.mpr ⟨by omega,⟨_,hId⟩⟩,?_⟩
  rw[hId,Nat.mul_div_cancel_left _ (by omega:0<b)]
  have F:=Nat.mul_le_mul_right (geo b (j-1)+1) (show 1≤b by omega)
  omega

private theorem other_digit_good (b H t h d:ℕ) (hb:2≤b) (hSize:geo b (h+1)<H)
    (ht:t<H) (hd:d∈digits b H t) (hNe:d≠b-1):
    Good b (H-1) ((t+H*d)/b) h:=by
  let q:=(t+H*d)/b
  have E:b*q=t+H*d:=digit_step hd
  have hdlt:d<b:=(mem_digits.mp hd).1
  have hH:0<H:=by omega
  have H1:H-1+1=H:=by omega
  have hQ:q<H:=by
    have L:=Nat.mul_le_mul_left H (show d+1≤b by omega)
    rw[Nat.mul_add,Nat.mul_one,mul_comm H b] at L
    exact Nat.lt_of_mul_lt_mul_left (by omega:b*q<b*H)
  have hNo:∀ k≤h,q+geo b k≠H-1:=by
    intro k hk hEq
    have g:=geo_mono b (k+1) (h+1) hb (by omega)
    have hG:geo b (k+1)<H:=by omega
    have F:t+geo b (k+1)+H*d=b*H:=by
      rw[geo]
      nlinarith only[E,congrArg (fun x:ℕ=>b*x) hEq,
        congrArg (fun x:ℕ=>b*x) H1]
    have L:=Nat.mul_le_mul_left H (show d+2≤b by omega)
    rw[Nat.mul_add,mul_comm H b] at L
    omega
  refine ⟨?_,?_,fun j _ hj=>hNo j hj⟩
  · have G:=geo_mono b h (h+1) hb (by omega);omega
  · have N:=hNo 0 (by omega)
    simp only[geo,add_zero] at N
    omega

/-- An exceptional terminal value is unreachable in an entirely coprime
window: the unique possible history reaches the forbidden upper endpoint. -/
theorem nonsingular_exception_card (b H t h j:ℕ) (hb:2≤b)
    (hSize:geo b h<H) (ht:t<H) (hj:0<j) (hjh:j≤h)
    (hEq:t+geo b j=H) (hC:∀ i<h,b.Coprime (H-i)):
    (actual b H t h).card=0 := by
  induction h generalizing H t j with
  | zero=>omega
  | succ h ih=>
    have hH:h+1<H:=by have E:=geo_ge b (h+1) hb;omega
    have C:b.Coprime H:=by simpa using hC 0 (by omega)
    obtain ⟨d,hd,hD⟩:=digits_unique b H t hb C
    obtain ⟨hMax,hMaxEq⟩:=max_exception b H t j hb hj hEq
    have D:d=b-1:=by
      rw[hD] at hMax
      exact (Finset.mem_singleton.mp hMax).symm
    rw[actual_card_step b H t h hb ht hH,hD,Finset.sum_singleton,D]
    by_cases hJ:j=1
    · simp[hJ,geo] at hMaxEq
      rw[hMaxEq]
      simp
    · have hJ':0<j-1:=by omega
      have L:=geo_ge b (j-1) hb
      have hQ:(t+H*(b-1))/b<H-1:=by omega
      rw[if_pos hQ]
      have hSize':geo b h<H-1:=by
        have G:=geo_mono b h (h+1) hb (by omega);omega
      apply ih (H-1) ((t+H*(b-1))/b) (j-1) hSize' hQ hJ' (by omega) hMaxEq
      intro i hi
      rw[show (H-1)-i=H-(i+1) by omega]
      exact hC (i+1) (by omega)


/-- Exact boundary correction with one singular modulus. If the forced
boundary prefix has not yet passed that modulus there is no predecessor;
if it has, exactly one of the b formal branches is lost. -/
theorem single_singular_exception_card (b H t h j s:ℕ) (hb:2≤b)
    (hSize:geo b h<H) (ht:t<H) (hj:0<j) (hjh:j≤h)
    (hEq:t+geo b j=H) (hs:s<h) (hD:b∣H-s)
    (hC:∀ i<h,i≠s→b.Coprime (H-i)):
    (actual b H t h).card=if j ≤ s then 0 else b-1 := by
  induction h generalizing H t j s with
  | zero=>omega
  | succ h ih=>
    have hH:h+1<H:=by have E:=geo_ge b (h+1) hb;omega
    have hSize':geo b h<H-1:=by
      have G:=geo_mono b h (h+1) hb (by omega);omega
    obtain ⟨hMax,hMaxEq⟩:=max_exception b H t j hb hj hEq
    rw[actual_card_step b H t h hb ht hH]
    by_cases hS:s=0
    · subst s
      simp only[Nat.sub_zero] at hD
      rw[if_neg (by omega:¬j≤0)]
      have hGeoDv:b∣geo b j:=by
        conv_rhs=>rw[show j=j-1+1 by omega,geo]
        exact dvd_mul_right _ _
      have hT:b∣t:=by
        have E:b∣t+geo b j:=by rwa[hEq]
        exact (Nat.dvd_add_iff_left hGeoDv).mpr E
      have hDigits:digits b H t=Finset.range b:=by rw[digits_singular b H t hD,if_pos hT]
      have hTailC:∀ i<h,b.Coprime ((H-1)-i):=by
        intro i hi
        rw[show (H-1)-i=H-(i+1) by omega]
        exact hC (i+1) (by omega) (by omega)
      have each:∀ d∈digits b H t,
          (if (t+H*d)/b<H-1 then (actual b (H-1) ((t+H*d)/b) h).card else 0)
          = (if d≠b-1 then 1 else 0):=by
        intro d hd
        by_cases hNe:d=b-1
        · subst d
          rw[if_neg (show ¬(b-1≠b-1) by simp)]
          by_cases hJ:j=1
          · simp[hJ,geo] at hMaxEq
            rw[hMaxEq]
            simp
          · have L:=geo_ge b (j-1) hb
            have hQ:(t+H*(b-1))/b<H-1:=by omega
            rw[if_pos hQ]
            exact nonsingular_exception_card b (H-1) ((t+H*(b-1))/b) h (j-1)
              hb hSize' hQ (by omega) (by omega) hMaxEq hTailC
        · have G:=other_digit_good b H t h d hb hSize ht hd hNe
          rw[if_pos G.2.1,if_pos hNe,actual_eq_pre b (H-1) ((t+H*d)/b) h hb G]
          exact nonsingular_card b (H-1) ((t+H*d)/b) h hb G hTailC
      rw[Finset.sum_congr rfl each,←Finset.card_filter,hDigits]
      have E:(Finset.range b).filter (fun d=>d≠b-1)=(Finset.range b).erase (b-1):=by
        ext d;simp[and_comm]
      rw[E,Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),Finset.card_range]
    · have C:b.Coprime H:=by simpa using hC 0 (by omega) (by omega)
      obtain ⟨d,hd,hDg⟩:=digits_unique b H t hb C
      have D:d=b-1:=by
        rw[hDg] at hMax
        exact (Finset.mem_singleton.mp hMax).symm
      rw[hDg,Finset.sum_singleton,D]
      by_cases hJ:j=1
      · simp[hJ,geo] at hMaxEq
        rw[hMaxEq,if_neg (by omega),if_pos (by omega:j ≤ s)]
      · have L:=geo_ge b (j-1) hb
        have hQ:(t+H*(b-1))/b<H-1:=by omega
        rw[if_pos hQ]
        have hD':b∣(H-1)-(s-1):=by rwa[show (H-1)-(s-1)=H-s by omega]
        have hC':∀ i<h,i≠s-1→b.Coprime ((H-1)-i):=by
          intro i hi hne
          rw[show (H-1)-i=H-(i+1) by omega]
          exact hC (i+1) (by omega) (by omega)
        rw[ih (H-1) ((t+H*(b-1))/b) (j-1) (s-1) hSize' hQ
          (by omega) (by omega) hMaxEq (by omega) hD' hC']
        have E:(j-1 ≤ s-1)↔j ≤ s:=by omega
        simp[E]

/-- At each of the b exceptional terminal deficits in a prime-base b
window, the exact number of actual predecessor seeds is determined by
the comparison of its prefix length with H mod b. -/
theorem prime_exception_card (b H t j:ℕ) (hp:b.Prime)
    (hSize:geo b b<H) (ht:t<H) (hj:0<j) (hjh:j≤b)
    (hEq:t+geo b j=H):
    (actual b H t b).card=if j ≤ H%b then 0 else b-1 := by
  have hb:=hp.two_le
  have hH:b≤H:=by have E:=geo_ge b b hb;omega
  obtain ⟨D,C⟩:=prime_block_singular b H hp hH
  exact single_singular_exception_card b H t b j (H%b) hb hSize ht hj hjh hEq
    (Nat.mod_lt _ (by omega)) D C

/-- Complete local classification over every terminal state, including
the b upper-boundary exceptions, for prime bases. -/
theorem prime_block_all (b H t:ℕ) (hp:b.Prime) (hSize:geo b b<H) (ht:t<H):
    ((∃j,0<j ∧ j≤b ∧ t+geo b j=H) ∧
       ∃j,0<j ∧ j≤b ∧ t+geo b j=H ∧
         (actual b H t b).card=if j ≤ H%b then 0 else b-1) ∨
    ((∀j,0<j→j≤b→t+geo b j≠H) ∧
      ((actual b H t b).card=0 ∨ (actual b H t b).card=b)) := by
  by_cases he:∃j,0<j ∧ j≤b ∧ t+geo b j=H
  · obtain ⟨j,hj,hjh,hEq⟩:=he
    exact Or.inl ⟨⟨j,hj,hjh,hEq⟩,j,hj,hjh,hEq,prime_exception_card b H t j hp hSize ht hj hjh hEq⟩
  · right
    have E:∀j,0<j→j≤b→t+geo b j≠H:=by
      intro j hj hjh hEq
      exact he ⟨j,hj,hjh,hEq⟩
    have G:Good b H t b:=⟨hSize,ht,E⟩
    refine ⟨E,?_⟩
    rw[actual_eq_pre b H t b hp.two_le G]
    exact (prime_block_card b H t hp G).1


private def hits (b H:ℕ):Finset ℕ :=
  (Finset.range H).filter (fun t=>0<(actual b H t b).card)

private def exceptionalHits (b H:ℕ):Finset ℕ :=
  (hits b H).filter (fun t=>(actual b H t b).card=b-1)

private theorem exceptional_hits_card (b H:ℕ) (hp:b.Prime) (hSize:geo b b<H):
    (exceptionalHits b H).card=b-H%b := by
  have hb:=hp.two_le
  have hMod:H%b<b:=Nat.mod_lt _ (by omega)
  let I:Finset ℕ:=Finset.Ico (H%b) b
  let f:ℕ→ℕ:=fun i=>H-geo b (i+1)
  have heq:exceptionalHits b H=I.image f:=by
    ext t
    simp only[exceptionalHits,hits,Finset.mem_filter,Finset.mem_range,Finset.mem_image]
    constructor
    · rintro ⟨⟨ht,hPos⟩,hCard⟩
      rcases prime_block_all b H t hp hSize ht with ⟨_,j,hj,hjh,hEq,hC⟩|⟨_,hC|hC⟩
      · have hJ:¬j≤H%b:=by
          intro h
          rw[if_pos h] at hC
          omega
        refine ⟨j-1,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
        dsimp[f]
        rw[show j-1+1=j by omega]
        omega
      · omega
      · omega
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨hi0,hiB⟩:=Finset.mem_Ico.mp hi
      have g:=geo_mono b (i+1) b hb (by omega)
      have gg:=geo_ge b (i+1) hb
      have ht:f i<H:=by dsimp[f];omega
      have hEq:f i+geo b (i+1)=H:=by dsimp[f];omega
      have hC:=prime_exception_card b H (f i) (i+1) hp hSize ht (by omega) (by omega) hEq
      rw[if_neg (by omega:¬i+1≤H%b)] at hC
      exact ⟨⟨ht,by omega⟩,hC⟩
  have inj:Set.InjOn f ↑I:=by
    intro i hi j hj he
    have hiB: i<b:=(Finset.mem_Ico.mp hi).2
    have hjB: j<b:=(Finset.mem_Ico.mp hj).2
    have G:=geo_mono b (i+1) b hb (by omega)
    have J:=geo_mono b (j+1) b hb (by omega)
    change H-geo b (i+1)=H-geo b (j+1) at he
    by_contra! h
    rcases lt_or_gt_of_ne h with hlt|hlt
    · have E:=geo_mono b (i+1) (j+1) hb (by omega)
      omega
    · have E:=geo_mono b (j+1) (i+1) hb (by omega)
      omega
  rw[heq,Finset.card_image_of_injOn inj]
  exact Nat.card_Ico (H%b) b

private theorem sum_fibers (b H:ℕ) (hp:b.Prime) (hSize:geo b b<H):
    ∑ t∈hits b H,(actual b H t b).card=H-b := by
  have hb:=hp.two_le
  have hH:b<H:=by have E:=geo_ge b b hb;omega
  have hU:(hits b H).biUnion (fun t=>actual b H t b)=Finset.range (H-b):=by
    ext x
    simp only[Finset.mem_biUnion,Finset.mem_range]
    constructor
    · rintro ⟨t,ht,hx⟩
      exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    · intro hx
      let t:=rumorSeq b (H-b) x b
      have ht:t<H:=by
        have E:=state_bound b (H-b) x b (by omega) hx
        dsimp[t];omega
      have hxA:x∈actual b H t b:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx,rfl⟩
      exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,Finset.card_pos.mpr ⟨x,hxA⟩⟩,hxA⟩
  have hDis:(↑(hits b H):Set ℕ).PairwiseDisjoint (fun t=>actual b H t b):=by
    intro t ht u hu hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  rw[←Finset.card_biUnion hDis,hU,Finset.card_range]

/-- Every sufficiently late prime-base b-step map has exactly floor(H/b)
reachable terminal states. The b-1-fold boundary fibers supply the exact
correction to the ordinary b-fold fibers. -/
theorem prime_hits_card (b H:ℕ) (hp:b.Prime) (hSize:geo b b<H):
    (hits b H).card=H/b := by
  have hb:=hp.two_le
  have hH:b<H:=by have E:=geo_ge b b hb;omega
  have hMod:H%b<b:=Nat.mod_lt _ (by omega)
  have each:∀ t∈hits b H, (actual b H t b).card+
      (if (actual b H t b).card=b-1 then 1 else 0)=b:=by
    intro t ht
    obtain ⟨ht,hPos⟩:=Finset.mem_filter.mp ht
    have ht':t<H:=Finset.mem_range.mp ht
    rcases prime_block_all b H t hp hSize ht' with ⟨_,j,hj,hjh,hEq,hC⟩|⟨_,hC|hC⟩
    · by_cases E:j ≤ H%b
      · rw[if_pos E] at hC
        omega
      · rw[if_neg E] at hC
        rw[hC,if_pos rfl]
        omega
    · omega
    · rw[hC,if_neg (by omega:b≠b-1)]
      omega
  have S:(∑ t∈hits b H,((actual b H t b).card+
      (if (actual b H t b).card=b-1 then 1 else 0)))=
        (hits b H).card*b:=by
    rw[Finset.sum_congr rfl each,Finset.sum_const,nsmul_eq_mul]
    rfl
  rw[Finset.sum_add_distrib,sum_fibers b H hp hSize,←Finset.card_filter] at S
  change H-b+(exceptionalHits b H).card=(hits b H).card*b at S
  rw[exceptional_hits_card b H hp hSize] at S
  have D:=Nat.mod_add_div H b
  have E:(hits b H).card*b=(H/b)*b:=by
    rw[mul_comm (H/b) b]
    omega
  exact Nat.eq_of_mul_eq_mul_right (by omega:0<b) E


private def full (b H:ℕ):Finset ℕ :=
  (hits b H).filter (fun t=>(actual b H t b).card=b)

private def positiveFull (b H:ℕ):Finset ℕ := (full b H).erase 0

/-- At the aligned layer H ≡ b-1 mod b, only one reachable exceptional
terminal value remains. Apart from zero, exactly floor(H/b)-2 full-fiber
terminal states need to be treated. -/
theorem aligned_full_count (b H:ℕ) (hp:b.Prime) (hSize:geo b b<H)
    (hAlign:H%b=b-1):
    (positiveFull b H).card=H/b-2 := by
  have hb:=hp.two_le
  have E:(hits b H).filter (fun t=>¬(actual b H t b).card=b-1)=full b H:=by
    ext t
    simp only[full,Finset.mem_filter]
    constructor
    · rintro ⟨ht,hNe⟩
      have ⟨htB,hPos⟩:=Finset.mem_filter.mp ht
      have ht':t<H:=Finset.mem_range.mp htB
      rcases prime_block_all b H t hp hSize ht' with ⟨_,j,hj,hjh,hEq,hC⟩|⟨_,hC|hC⟩
      · by_cases hJ:j ≤ H%b
        · rw[if_pos hJ] at hC;omega
        · rw[if_neg hJ] at hC;exact False.elim (hNe hC)
      · omega
      · exact ⟨ht,hC⟩
    · rintro ⟨ht,hC⟩
      exact ⟨ht,by omega⟩
  have P:=Finset.card_filter_add_card_filter_not (s:=hits b H)
    (fun t=>(actual b H t b).card=b-1)
  change (exceptionalHits b H).card+_=(hits b H).card at P
  rw[E,exceptional_hits_card b H hp hSize,prime_hits_card b H hp hSize,hAlign] at P
  have G:Good b H 0 b:=good_of_safe b H 0 b hb (by omega)
  have hZero:(actual b H 0 b).card=b:=by
    rw[actual_eq_pre b H 0 b hb G]
    exact (prime_block_card b H 0 hp G).2 rfl
  have Z:0∈full b H:=Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩,hZero⟩
  rw[positiveFull,Finset.card_erase_of_mem Z]
  omega

private theorem shifted (b n z0 off k:ℕ):
    rumorSeq b (n+off) (rumorSeq b n z0 off) k=rumorSeq b n z0 (off+k) := by
  induction k with
  | zero=>simp[rumorSeq]
  | succ k ih=>
    rw[show off+(k+1)=off+k+1 by omega,rumorSeq,rumorSeq,ih]
    congr 1
    omega

private theorem positive_state_bound (b n z0 off:ℕ) (hn:0<n) (ho:0<off):
    rumorSeq b n z0 off<n+off:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:off≠0)
  rw[rumorSeq]
  have E:=Nat.mod_lt (b*rumorSeq b n z0 k) (show 0<k+1+n by omega)
  omega

/-- A prime-base orbit can be reduced at any sufficiently late aligned
layer to one of the full fibers or to exactly one explicit deficit.
This uses the actual finite predecessor set, not just a relaxed congruence. -/
theorem aligned_orbit (b n z0 H:ℕ) (hp:b.Prime) (hn:0<n)
    (hSize:geo b b<H) (hAlign:H%b=b-1) (hH:n+b+1≤H):
    let t:=rumorSeq b n z0 (H-n)
    t=0 ∨ t∈positiveFull b H ∨ t=H-geo b b := by
  dsimp only
  let off:=H-b-n
  let x:=rumorSeq b n z0 off
  let t:=rumorSeq b n z0 (H-n)
  have hOff:0<off:=by dsimp[off];omega
  have M:n+off=H-b:=by dsimp[off];omega
  have T:off+b=H-n:=by dsimp[off];omega
  have hx:x<H-b:=by
    have Q:=positive_state_bound b n z0 off hn hOff
    dsimp[x];omega
  have hT:rumorSeq b (H-b) x b=t:=by
    rw[←M]
    dsimp[x,t]
    rw[shifted,T]
  have ht:t<H:=by
    have Q:=positive_state_bound b n z0 (H-n) hn (by omega)
    dsimp[t];omega
  have PA:x∈actual b H t b:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx,hT⟩
  have hPos:=Finset.card_pos.mpr ⟨x,PA⟩
  change t=0 ∨ t∈positiveFull b H ∨ t=H-geo b b
  by_cases h0:t=0
  · exact Or.inl h0
  right
  rcases prime_block_all b H t hp hSize ht with ⟨_,j,hj,hjh,hEq,hC⟩|⟨_,hC|hC⟩
  · right
    rw[hAlign] at hC
    have E:¬j≤b-1:=by
      intro h
      rw[if_pos h] at hC
      omega
    have J:j=b:=by omega
    rw[J] at hEq
    omega
  · omega
  · left
    exact Finset.mem_erase.mpr ⟨h0,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,hPos⟩,hC⟩⟩

end PrimeBlock153
namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private def reach (b M:ℕ) : ℕ→Finset ℕ
  | 0=>Finset.range M
  | h+1=>(reach b M h).image (fun x=>b*x%(M+h+1))

private theorem reach_bound (b M h x:ℕ) (hM:0<M) (hx:x∈reach b M h):
    x<M+h:=by
  cases h with
  | zero=>simpa[reach] using hx
  | succ h=>
    rw[reach,Finset.mem_image] at hx
    obtain ⟨y,hy,rfl⟩:=hx
    exact Nat.mod_lt _ (by omega)

private theorem reach_eq (b M h:ℕ):
    reach b M h=(Finset.range M).image (fun x=>rumorSeq b M x h):=by
  induction h with
  | zero=>simp[reach,rumorSeq]
  | succ h ih=>
    rw[reach,ih,Finset.image_image]
    congr 1
    funext x
    change b*rumorSeq b M x h%(M+h+1)=b*rumorSeq b M x h%(h+1+M)
    rw[show M+h+1=h+1+M by omega]

private theorem residue_inj (b M x y:ℕ) (hC: M.Coprime b)
    (hx:x<M) (hy:y<M) (hEq:b*x%M=b*y%M):x=y:=by
  exact (Nat.ModEq.cancel_left_of_coprime hC (show b*x ≡ b*y [MOD M] from hEq)).eq_of_lt_of_lt hx hy

private theorem coprime_step (b M h:ℕ) (hM:0<M)
    (hC:(M+h+1).Coprime b):
    (reach b M (h+1)).card=(reach b M h).card:=by
  rw[reach]
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  exact residue_inj b (M+h+1) x y hC
    (by have E:=reach_bound b M h x hM hx;omega)
    (by have E:=reach_bound b M h y hM hy;omega) he

private theorem prefix_card (b M h:ℕ) (hM:0<M)
    (hC:∀ i<h,(M+i+1).Coprime b):
    (reach b M h).card=M:=by
  induction h with
  | zero=>simp[reach]
  | succ h ih=>
    rw[coprime_step b M h hM (hC h (by omega))]
    exact ih (fun i hi=>hC i (by omega))

private theorem suffix_card (b M a k:ℕ) (hM:0<M)
    (hC:∀ i,k>i→(M+a+i+1).Coprime b):
    (reach b M (a+k)).card=(reach b M a).card:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw[show a+(k+1)=a+k+1 by omega,coprime_step b M (a+k) hM (by simpa[add_assoc] using hC k (by omega))]
    exact ih (fun i hi=>hC i (by omega))

/-- The singular fiber consists of b distinct values below b*Q. -/
private def fiber (b Q t:ℕ):Finset ℕ:=(Finset.range b).image (fun i=>t+Q*i)

private theorem fiber_card (b Q t:ℕ) (hQ:0<Q):
    (fiber b Q t).card=b:=by
  unfold fiber
  rw[Finset.card_image_of_injective]
  · simp
  · intro x y he
    change t+Q*x=t+Q*y at he
    exact Nat.eq_of_mul_eq_mul_left hQ (by omega:Q*x=Q*y)

private theorem fiber_bound (b Q t x:ℕ) (ht:t<Q) (hx:x∈fiber b Q t):
    x<b*Q:=by
  rw[fiber,Finset.mem_image] at hx
  obtain ⟨i,hi,rfl⟩:=hx
  have I:i<b:=Finset.mem_range.mp hi
  have E:=Nat.mul_le_mul_left Q (show i+1≤b by omega)
  rw[Nat.mul_add,Nat.mul_one,mul_comm Q b] at E
  omega

private theorem fiber_mod (b Q t x:ℕ) (ht:t<Q) (hx:x∈fiber b Q t):
    x%Q=t:=by
  rw[fiber,Finset.mem_image] at hx
  obtain ⟨i,hi,rfl⟩:=hx
  rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]

private theorem singular_image (b Q:ℕ) (hQ:0<Q) (hb:0<b) (S:Finset ℕ)
    (hReach:∀ t<Q,∃ x∈S,x%Q=t):
    (S.image (fun x=>b*x%(b*Q))).card=Q:=by
  have E:S.image (fun x=>b*x%(b*Q))=(Finset.range Q).image (fun t=>b*t):=by
    ext y
    simp only[Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw[Nat.mul_mod_mul_left]
      exact ⟨x%Q,Nat.mod_lt _ hQ,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨x,hx,hxq⟩:=hReach t ht
      refine ⟨x,hx,?_⟩
      rw[Nat.mul_mod_mul_left,hxq]
  rw[E,Finset.card_image_of_injective]
  · simp
  · intro x y he
    exact Nat.eq_of_mul_eq_mul_left hb he

private theorem lost_fiber_subset (b Q t:ℕ) (S:Finset ℕ)
    (ht:t<Q) (hMiss:¬∃ x∈S,x%Q=t):
    fiber b Q t⊆(Finset.range (b*Q))\S:=by
  intro x hx
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (fiber_bound b Q t x ht hx),?_⟩
  intro hXS
  exact hMiss ⟨x,hXS,fiber_mod b Q t x ht hx⟩

private theorem singular_surjective_small_deficit (b Q:ℕ) (hQ:0<Q)
    (S:Finset ℕ) (hSub:S⊆Finset.range (b*Q))
    (hSmall:b*Q-S.card<b):
    ∀ t<Q,∃ x∈S,x%Q=t:=by
  intro t ht
  by_contra! h
  have hMiss:¬∃ x∈S,x%Q=t:=by push_neg;exact h
  have E:=Finset.card_le_card (lost_fiber_subset b Q t S ht hMiss)
  rw[fiber_card b Q t hQ,Finset.card_sdiff_of_subset hSub,Finset.card_range] at E
  omega

private theorem full_missing_fiber (b Q t:ℕ) (hQ:0<Q) (S:Finset ℕ)
    (hSub:S⊆Finset.range (b*Q)) (hCard:b*Q-S.card=b)
    (ht:t<Q) (hMiss:¬∃ x∈S,x%Q=t):
    (Finset.range (b*Q))\S=fiber b Q t:=by
  have E:=lost_fiber_subset b Q t S ht hMiss
  symm
  apply Finset.eq_of_subset_of_card_le E
  rw[Finset.card_sdiff_of_subset hSub,Finset.card_range,hCard,fiber_card b Q t hQ]

/-- At the final nonsingular layer a newly excluded endpoint produces
a second explicit missing state. -/
private theorem last_hole (b M h:ℕ) (hM:0<M) (hb:0<b)
    (hB:b≤M+h) (hC:(M+h+1).Coprime b):
    M+h+1-b∉reach b M (h+1):=by
  intro H
  rw[reach,Finset.mem_image] at H
  obtain ⟨x,hx,hEq⟩:=H
  have hxB:=reach_bound b M h x hM hx
  have E:b*(M+h)%(M+h+1)=M+h+1-b:=by
    have I:b*(M+h)+(b)=b*(M+h+1):=by ring
    have J:b*(M+h)=(b-1)*(M+h+1)+(M+h+1-b):=by
      have K:b-1+1=b:=by omega
      have L:=congrArg (fun z:ℕ=>z*(M+h+1)) K
      rw[Nat.add_mul,Nat.one_mul] at L
      omega
    rw[J,Nat.mul_comm (b-1) (M+h+1),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have he:=residue_inj b (M+h+1) x (M+h) hC (by omega) (by omega) (hEq.trans E.symm)
  omega

private theorem missing_forward (b M h y:ℕ) (hM:0<M)
    (hy:y<M+h+1) (hMiss:y∉reach b M h) (hC:(M+h+1).Coprime b):
    b*y%(M+h+1)∉reach b M (h+1):=by
  intro H
  rw[reach,Finset.mem_image] at H
  obtain ⟨x,hx,hEq⟩:=H
  have hxB:=reach_bound b M h x hM hx
  have E:=residue_inj b (M+h+1) x y hC (by omega) hy hEq
  exact hMiss (E ▸ hx)


private theorem window_coprime (b H i:ℕ) (hp:b.Prime) (hH:b<H)
    (hi:i<b) (hne:i≠H%b):
    (H-i).Coprime b:=by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hDv
  have E:(H-i)+i=H:=by omega
  have F:H%b=i:=by
    rw[←E,Nat.add_mod,Nat.mod_eq_zero_of_dvd hDv,Nat.mod_eq_of_lt hi,zero_add,Nat.mod_eq_of_lt hi]
  exact hne F.symm

private theorem singular_last_survives (b H Q:ℕ) (hp:b.Prime) (hH:b<H)
    (hHQ:H=b*Q) (hExcept:¬(b=2 ∧ H=4)):
    ∀ t<Q,∃ x∈reach b (H-b) (b-1),x%Q=t:=by
  have hb:=hp.two_le
  have hQ:0<Q:=by
    by_contra! h
    have hh:Q=0:=by omega
    rw[hh,mul_zero] at hHQ
    omega
  have hQ1:1<Q:=by
    by_contra! h
    have hh:Q=1:=by omega
    rw[hh,mul_one] at hHQ
    omega
  have hMod:H%b=0:=by rw[hHQ,Nat.mul_mod_right]
  let M:=H-b
  let S:=reach b M (b-1)
  have hM:0<M:=by dsimp[M];omega
  have hC:∀ i<b-1,(M+i+1).Coprime b:=by
    intro i hi
    have E:M+i+1=H-(b-i-1):=by dsimp[M];omega
    rw[E]
    exact window_coprime b H (b-i-1) hp hH (by omega) (by omega)
  have hCard:S.card=M:=prefix_card b M (b-1) hM hC
  have hSub:S⊆Finset.range (b*Q):=by
    intro x hx
    apply Finset.mem_range.mpr
    have E:=reach_bound b M (b-1) x hM hx
    dsimp[M] at E
    omega
  intro t ht
  by_contra! h
  have hMiss:¬∃ x∈S,x%Q=t:=by push_neg;exact h
  have hComp:(Finset.range (b*Q))\S=fiber b Q t:=
    full_missing_fiber b Q t hQ S hSub (by dsimp[M] at hCard;omega) ht hMiss
  have hHole1:H-1∉S:=by
    intro hx
    have E:=reach_bound b M (b-1) (H-1) hM hx
    dsimp[M] at E
    omega
  have hB2:b≤H-2:=by
    have L:=Nat.mul_le_mul_left b (show 2≤Q by omega)
    omega
  have hHole2:H-1-b∉S:=by
    have E:=last_hole b M (b-2) hM hp.pos (by dsimp[M];omega) (hC (b-2) (by omega))
    have R:M+(b-2)+1=H-1:=by dsimp[M];omega
    have T:b-2+1=b-1:=by omega
    rw[R,T] at E
    exact E
  have getMod (y:ℕ)(hy:y<H)(hY:y∉S):y%Q=t:=by
    have E:y∈(Finset.range (b*Q))\S:=Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega),hY⟩
    rw[hComp] at E
    exact fiber_mod b Q t y ht E
  have mod1:=getMod (H-1) (by omega) hHole1
  have mod2:=getMod (H-1-b) (by omega) hHole2
  have d0:=Nat.sub_mod_eq_zero_of_mod_eq (mod1.trans mod2.symm)
  rw[show H-1-(H-1-b)=b by omega] at d0
  have hD:Q∣b:=Nat.dvd_of_mod_eq_zero d0
  have hQb:Q=b:=by
    rcases (Nat.dvd_prime hp).mp hD with E|E
    · omega
    · exact E
  have hHb:H=b^2:=by rw[hHQ,hQb,pow_two]
  have hb3:3≤b:=by
    by_contra! h
    have E:b=2:=by omega
    apply hExcept
    exact ⟨E,by rw[hHb,E];decide⟩
  have hB3:b≤H-3:=by
    have L:=Nat.mul_le_mul_left b hb3
    rw[←pow_two,←hHb] at L
    omega
  have hHolePrev:H-2-b∉reach b M (b-2):=by
    have E:=last_hole b M (b-3) hM hp.pos (by dsimp[M];omega) (hC (b-3) (by omega))
    have R:M+(b-3)+1=H-2:=by dsimp[M];omega
    have T:b-3+1=b-2:=by omega
    rw[R,T] at E
    exact E
  have hHoleImage:=missing_forward b M (b-2) (H-2-b) hM (by dsimp[M];omega)
    hHolePrev (hC (b-2) (by omega))
  have R:M+(b-2)+1=H-1:=by dsimp[M];omega
  have T:b-2+1=b-1:=by omega
  rw[R,T] at hHoleImage
  have hPoly:b*(H-2-b)=(b-2)*(H-1)+(H-b-2):=by
    have J:(H-2-b)+2+b=H:=by omega
    have K:(b-2)+2=b:=by omega
    have L:(H-1)+1=H:=by omega
    have P:(H-b-2)+b+2=H:=by omega
    nlinarith only[hHb,congrArg (fun z:ℕ=>b*z) J,
      congrArg (fun z:ℕ=>z*(H-1)) K,congrArg (fun z:ℕ=>b*z) L,P,L,K]
  have hEq:b*(H-2-b)%(H-1)=H-b-2:=by
    rw[hPoly,Nat.mul_comm (b-2) (H-1),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  rw[hEq] at hHoleImage
  have mod3:=getMod (H-b-2) (by omega) hHoleImage
  have d1:=Nat.sub_mod_eq_zero_of_mod_eq (mod1.trans mod3.symm)
  rw[show H-1-(H-b-2)=b+1 by omega,hQb] at d1
  have D:b∣b+1:=Nat.dvd_of_mod_eq_zero d1
  have E:=Nat.dvd_sub D (dvd_refl b)
  have F:b∣1:=by simpa using E
  exact hp.not_dvd_one F

/-- Exact image size for every prime base and every nontrivial b-step
window, without the geometric-deficit threshold. The sole exceptional
window is b=2,H=4. -/
theorem prime_image_card (b H:ℕ) (hp:b.Prime) (hH:b<H)
    (hExcept:¬(b=2 ∧ H=4)):
    (reach b (H-b) b).card=H/b:=by
  have hb:=hp.two_le
  let M:=H-b
  let s:=H%b
  let k:=b-s
  let Q:=H/b
  have hs:s<b:=Nat.mod_lt _ hp.pos
  have hQ:0<Q:=Nat.div_pos (by omega) hp.pos
  have hHQ:b*Q+s=H:=by
    have E:=Nat.mod_add_div H b
    dsimp[Q,s];omega
  have hk:0<k:=by dsimp[k];omega
  have hkB:k≤b:=Nat.sub_le _ _
  have hM:0<M:=by dsimp[M];omega
  have hMK:M+k=b*Q:=by dsimp[M,k,s,Q] at *;omega
  have hC:∀ i<k-1,(M+i+1).Coprime b:=by
    intro i hi
    have E:M+i+1=H-(b-i-1):=by dsimp[M];omega
    rw[E]
    exact window_coprime b H (b-i-1) hp hH (by omega) (by dsimp[k] at hi;omega)
  let S:=reach b M (k-1)
  have hCard:S.card=M:=prefix_card b M (k-1) hM hC
  have hSub:S⊆Finset.range (b*Q):=by
    intro x hx
    have E:=reach_bound b M (k-1) x hM hx
    exact Finset.mem_range.mpr (by omega)
  have hAll:∀ t<Q,∃ x∈S,x%Q=t:=by
    by_cases hz:s=0
    · have hK:k=b:=by dsimp[k];omega
      dsimp[S]
      rw[hK]
      exact singular_last_survives b H Q hp hH (by omega) hExcept
    · apply singular_surjective_small_deficit b Q hQ S hSub
      dsimp[M] at hCard
      omega
  have hSing:(reach b M k).card=Q:=by
    rw[show k=k-1+1 by omega,reach]
    change (S.image (fun x=>b*x%(M+(k-1)+1))).card=Q
    rw[show M+(k-1)+1=b*Q by omega]
    exact singular_image b Q hQ hp.pos S hAll
  have hTail:∀ i,b-k>i→(M+k+i+1).Coprime b:=by
    intro i hi
    have E:M+k+i+1=H-(b-k-i-1):=by dsimp[M];omega
    rw[E]
    exact window_coprime b H (b-k-i-1) hp hH (by omega) (by dsimp[k] at *;omega)
  have Z:=suffix_card b M k (b-k) hM hTail
  rw[Nat.add_sub_of_le hkB,hSing] at Z
  exact Z

theorem exceptional_image_card : (reach 2 (4-2) 2).card=1 := by decide

/-- Exact forward image formula, with the unique small exception. -/
theorem forward_image_card (b H:ℕ) (hp:b.Prime) (hH:b<H):
    ((Finset.range (H-b)).image (fun x=>rumorSeq b (H-b) x b)).card=
      if b=2 ∧ H=4 then 1 else H/b := by
  rw[←reach_eq]
  by_cases h:b=2 ∧ H=4
  · obtain ⟨rfl,rfl⟩:=h
    rw[if_pos (by decide)]
    exact exceptional_image_card
  · rw[if_neg h]
    exact prime_image_card b H hp hH h


private theorem nonincrease (b M h k:ℕ):
    (reach b M (h+k)).card≤(reach b M h).card:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw[show h+(k+1)=h+k+1 by omega,reach]
    exact Finset.card_image_le.trans ih

/-- For *every* base the b-step image has at most floor(H/b) states.
At the singular layer the image fits in the multiples of b, and
later maps cannot increase its cardinality. -/
theorem all_base_image_bound (b H:ℕ) (hb:1<b) (hH:b<H):
    (reach b (H-b) b).card≤H/b:=by
  let M:=H-b
  let s:=H%b
  let k:=b-s
  let Q:=H/b
  have hs:s<b:=Nat.mod_lt _ (by omega)
  have hQ:0<Q:=Nat.div_pos (by omega) (by omega)
  have hHQ:b*Q+s=H:=by
    have E:=Nat.mod_add_div H b
    dsimp[Q,s];omega
  have hk:0<k:=by dsimp[k];omega
  have hkB:k≤b:=Nat.sub_le _ _
  have hMK:M+k=b*Q:=by dsimp[M,k,s,Q] at *;omega
  let S:=reach b M (k-1)
  have hS:(reach b M k).card≤Q:=by
    rw[show k=k-1+1 by omega,reach]
    change (S.image (fun x=>b*x%(M+(k-1)+1))).card≤Q
    rw[show M+(k-1)+1=b*Q by omega]
    have E:S.image (fun x=>b*x%(b*Q))⊆(Finset.range Q).image (fun t=>b*t):=by
      intro y hy
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
      rw[Nat.mul_mod_mul_left]
      exact Finset.mem_image.mpr ⟨x%Q,Finset.mem_range.mpr (Nat.mod_lt _ hQ),rfl⟩
    have D:=Finset.card_le_card E
    exact D.trans (Finset.card_image_le.trans (by simp))
  have N:=nonincrease b M k (b-k)
  rw[Nat.add_sub_of_le hkB] at N
  exact N.trans hS

private theorem zero_mem_reach (b M h:ℕ) (hM:0<M):0∈reach b M h:=by
  induction h with
  | zero=>simpa[reach] using hM
  | succ h ih=>
    rw[reach,Finset.mem_image]
    exact ⟨0,ih,by simp⟩

private def positiveTargets (b H:ℕ):Finset ℕ:=(reach b (H-b) b).erase 0

/-- Only H/b-1 positive targets need checking at a prime checkpoint. -/
theorem prime_target_count (b H:ℕ) (hp:b.Prime) (hH:b<H)
    (hExcept:¬(b=2 ∧ H=4)):
    (positiveTargets b H).card=H/b-1:=by
  rw[positiveTargets,Finset.card_erase_of_mem (zero_mem_reach b (H-b) b (by omega)),
    prime_image_card b H hp hH hExcept]

/-- At every checkpoint even composite bases have no more than H/b-1
positive targets, independently of any geometric threshold. -/
theorem all_target_bound (b H:ℕ) (hb:1<b) (hH:b<H):
    (positiveTargets b H).card≤H/b-1:=by
  rw[positiveTargets,Finset.card_erase_of_mem (zero_mem_reach b (H-b) b (by omega))]
  exact Nat.sub_le_sub_right (all_base_image_bound b H hb hH) 1

private theorem shifted155 (b n z0 off k:ℕ):
    rumorSeq b (n+off) (rumorSeq b n z0 off) k=rumorSeq b n z0 (off+k):=by
  induction k with
  | zero=>simp[rumorSeq]
  | succ k ih=>
    rw[show off+(k+1)=off+k+1 by omega,rumorSeq,rumorSeq,ih]
    congr 1
    omega

/-- A late orbit lies in this exact finite target set, unless it has
already reached zero. -/
theorem orbit_in_targets (b n z0 H:ℕ) (hn:0<n) (hH:n+b+1≤H):
    let t:=rumorSeq b n z0 (H-n)
    t=0 ∨ t∈positiveTargets b H:=by
  dsimp only
  let off:=H-b-n
  let x:=rumorSeq b n z0 off
  let t:=rumorSeq b n z0 (H-n)
  have ho:0<off:=by dsimp[off];omega
  have M:n+off=H-b:=by dsimp[off];omega
  have T:off+b=H-n:=by dsimp[off];omega
  have hx:x<H-b:=by
    obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (show off≠0 by omega)
    dsimp[x]
    rw[hj,rumorSeq]
    have E:=Nat.mod_lt (b*rumorSeq b n z0 j) (show 0<j+1+n by omega)
    omega
  have hT:rumorSeq b (H-b) x b=t:=by
    rw[←M]
    dsimp[x,t]
    rw[shifted155,T]
  change t=0 ∨ t∈positiveTargets b H
  by_cases h0:t=0
  · exact Or.inl h0
  · right
    apply Finset.mem_erase.mpr
    refine ⟨h0,?_⟩
    rw[reach_eq]
    exact Finset.mem_image.mpr ⟨x,Finset.mem_range.mpr hx,hT⟩

/-- Completing all positive targets at a single sufficiently late
checkpoint proves termination of the starting orbit. -/
theorem targets_terminate (b n z0 H:ℕ) (hn:0<n) (hH:n+b+1≤H)
    (hTarget:∀ t∈positiveTargets b H,∃ k,rumorSeq b H t k=0):
    ∃ k,rumorSeq b n z0 k=0:=by
  rcases orbit_in_targets b n z0 H hn hH with h|h
  · exact ⟨H-n,h⟩
  · obtain ⟨k,hk⟩:=hTarget _ h
    have Q:=shifted155 b n z0 (H-n) k
    rw[show n+(H-n)=H by omega] at Q
    exact ⟨H-n+k,Q.symm.trans hk⟩

end PrimeImage155
namespace PrimeImage155

/-- All short prime-base windows (length at most b) have exact image
size: unchanged until a singular modulus is traversed, then floor(H/b).
This includes the b-step theorem and its unique small exception. -/
theorem short_prime_image_card (b H h:ℕ) (hp:b.Prime) (hH:b<H)
    (hh:h≤b):
    (reach b (H-h) h).card =
      if h≤H%b then H-h
      else if b=2 ∧ H=4 ∧ h=2 then 1 else H/b := by
  have hb:=hp.two_le
  let M:=H-h
  let s:=H%b
  have hs:s<b:=Nat.mod_lt _ hp.pos
  have hM:0<M:=by dsimp[M];omega
  by_cases hNS:h≤H%b
  · rw[if_pos hNS]
    apply prefix_card b M h hM
    intro i hi
    have E:M+i+1=H-(h-i-1):=by dsimp[M];omega
    rw[E]
    exact window_coprime b H (h-i-1) hp hH (by omega) (by omega)
  rw[if_neg hNS]
  by_cases hFull:h=b
  · subst h
    by_cases hE:b=2 ∧ H=4
    · obtain ⟨rfl,rfl⟩:=hE
      rw[if_pos (by decide)]
      exact exceptional_image_card
    · rw[if_neg (fun E=>hE ⟨E.1,E.2.1⟩)]
      exact prime_image_card b H hp hH hE
  have hlt:h<b:=by omega
  rw[if_neg (by omega : ¬(b=2 ∧ H=4 ∧ h=2))]
  let k:=h-s
  let Q:=H/b
  have hQ:0<Q:=Nat.div_pos (by omega) hp.pos
  have hHQ:b*Q+s=H:=by
    have E:=Nat.mod_add_div H b
    dsimp[Q,s];omega
  have hk:0<k:=by dsimp[k,s];omega
  have hkB:k≤h:=Nat.sub_le _ _
  have hMK:M+k=b*Q:=by dsimp[M,k,s,Q] at *;omega
  have hC:∀ i<k-1,(M+i+1).Coprime b:=by
    intro i hi
    have E:M+i+1=H-(h-i-1):=by dsimp[M];omega
    rw[E]
    exact window_coprime b H (h-i-1) hp hH (by omega) (by dsimp[k,s] at hi;omega)
  let S:=reach b M (k-1)
  have hCard:S.card=M:=prefix_card b M (k-1) hM hC
  have hSub:S⊆Finset.range (b*Q):=by
    intro x hx
    have E:=reach_bound b M (k-1) x hM hx
    exact Finset.mem_range.mpr (by omega)
  have hAll:∀ t<Q,∃ x∈S,x%Q=t:=by
    apply singular_surjective_small_deficit b Q hQ S hSub
    dsimp[M] at hCard
    omega
  have hSing:(reach b M k).card=Q:=by
    rw[show k=k-1+1 by omega,reach]
    change (S.image (fun x=>b*x%(M+(k-1)+1))).card=Q
    rw[show M+(k-1)+1=b*Q by omega]
    exact singular_image b Q hQ hp.pos S hAll
  have hTail:∀ i,h-k>i→(M+k+i+1).Coprime b:=by
    intro i hi
    have E:M+k+i+1=H-(h-k-i-1):=by dsimp[M];omega
    rw[E]
    exact window_coprime b H (h-k-i-1) hp hH (by omega) (by dsimp[k,s] at *;omega)
  have Z:=suffix_card b M k (h-k) hM hTail
  rw[Nat.add_sub_of_le hkB,hSing] at Z
  exact Z


/-- The same short-window formula is valid even before the first
singular layer, for every positive initial modulus. -/
theorem every_short_prime_image_card (b H h:ℕ) (hp:b.Prime)
    (hH:h<H) (hh:h≤b):
    ((Finset.range (H-h)).image (fun x=>OMA.S_oeis_a177356.rumorSeq b (H-h) x h)).card =
      if h≤H%b then H-h
      else if b=2 ∧ H=4 ∧ h=2 then 1 else H/b := by
  rw[←reach_eq]
  by_cases hBig:b<H
  · exact short_prime_image_card b H h hp hBig hh
  by_cases hSmall:H<b
  · rw[Nat.mod_eq_of_lt hSmall,if_pos (by omega)]
    apply prefix_card b (H-h) h (by omega)
    intro i hi
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro D
    have E:=Nat.le_of_dvd (show 0<H-h+i+1 by omega) D
    omega
  have E:H=b:=by omega
  subst H
  rw[Nat.mod_self]
  by_cases h0:h=0
  · subst h
    simp[reach]
  rw[if_neg (by omega),if_neg (by omega),Nat.div_self hp.pos]
  have hM:0<b-h:=by omega
  have R:reach b (b-h) h={0}:=by
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h0
    rw[reach,show b-(j+1)+j+1=b by omega]
    ext t
    constructor
    · intro ht
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ht
      simp
    · intro ht
      have E:t=0:=Finset.mem_singleton.mp ht
      subst t
      exact Finset.mem_image.mpr ⟨0,zero_mem_reach b (b-(j+1)) j hM,by simp⟩
  rw[R,Finset.card_singleton]

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- The derivative at b of the polynomial with the usual base-b digits
of a. For bounded a this enumerates all independent quotient words. -/
private def wordCode (b:ℕ):ℕ→ℕ→ℕ
  | 0,_=>0
  | k+1,a=>wordCode b k (a%b^k)+(a/b^k)*(k+1)*b^k

private theorem res_add_digit (b k q a:ℕ) (hb:0<b) (ha:a < b^k):
    wordCode b (k+1) (q*b^k+a)=wordCode b k a+q*(k+1)*b^k := by
  rw[wordCode,Nat.mul_comm q (b^k),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ha]
  rw[Nat.mul_add_div (pow_pos hb k),Nat.div_eq_of_lt ha,add_zero]

private theorem shifted_one157 (b M x k:ℕ):
    rumorSeq b (M+1) (b*x%(M+1)) k=rumorSeq b M x (1+k) := by
  have E:=shifted155 b M x 1 k
  simpa only[rumorSeq,zero_add,add_comm 1 M] using E

/-- Each real trajectory yields a bounded quotient word and its exact
final-layer residue. This direction does not require prime base. -/
theorem word_upper157 (b M x k:ℕ) (hb:1 < b) (hM:0 < M) (hx:x < M) :
    ∃ a<b^k, rumorSeq b M x (k+1)=
      (b^(k+1)*x+b*wordCode b k a)%(M+k+1) := by
  induction k generalizing M x with
  | zero=>refine ⟨0,by simp,?_⟩;simp[rumorSeq,wordCode,add_comm 1 M]
  | succ k ih=>
    let y:=b*x%(M+1)
    let q:=b*x/(M+1)
    have hy:y < M+1:=Nat.mod_lt _ (by omega)
    have hq:q < b:=by
      apply (Nat.div_lt_iff_lt_mul (by omega:0 < M+1)).mpr
      exact Nat.mul_lt_mul_of_pos_left (by omega:x < M+1) (by omega)
    obtain ⟨a,ha,hA⟩:=ih (M+1) y (by omega) hy
    let a':=q*b^k+a
    have hA':a' < b^(k+1):=by
      have H:=Nat.mul_le_mul_right (b^k) (show q+1 ≤ b by omega)
      dsimp[a'];rw[pow_succ];nlinarith only[H,ha]
    refine ⟨a',hA',?_⟩
    have hC:=res_add_digit b k q a (by omega) ha
    change wordCode b (k+1) a'=wordCode b k a+q*(k+1)*b^k at hC
    have hDy:y+(M+1)*q=b*x:=Nat.mod_add_div _ _
    have hPow:=congrArg (fun z:ℕ=>b^(k+1)*z) hDy
    have hShift:=shifted_one157 b M x (k+1)
    change rumorSeq b (M+1) y (k+1)=rumorSeq b M x (1+(k+1)) at hShift
    rw[show k+1+1=1+(k+1) by omega,←hShift,hA,hC]
    have H:(M+1)+k+1=M+(k+1)+1:=by omega
    rw[H]
    let F:=M+(k+1)+1
    have E:b^(k+1)*y+b*wordCode b k a+(b^(k+1)*q)*F =
        b^(k+1+1)*x+b*(wordCode b k a+q*(k+1)*b^k):=by
      dsimp[F]
      rw[pow_succ b (k+1)] 
      have P:b^(k+1)=b^k*b:=pow_succ b k
      -- keep the shared factor explicit
      nlinarith only[hPow,P,congrArg (fun z:ℕ=>z*q*(k+1)) P]
    rw[show 1+(k+1)=k+1+1 by omega,←E]
    change (b^(k+1)*y+b*wordCode b k a)%F=(b^(k+1)*y+b*wordCode b k a+(b^(k+1)*q)*F)%F
    rw[mul_comm (b^(k+1)*q) F,Nat.add_mul_mod_self_left]

/-- At sufficiently wide aligned layers, all quotient words are
realized simultaneously. Start in the leftmost K-point part of each
fixed-modulus digit cylinder. The moving-modulus error remains bounded
by h*b^i−h and cannot cross a quotient boundary. -/
theorem coupled157 (b h K H:ℕ) (hb:1 < b) (hh:0 < h) (hK:h ≤ K)
    (hH:H=b^(h+1)*K) (k:ℕ) (hk:0 < k) (i a l e:ℕ)
    (hi:i+k=h) (ha:a < b^(k-1)) (hl:l < K) (he:e+h ≤ h*b^i):
    rumorSeq b (H-k) (b^(i+2)*K*a+b^(i+1)*l+e) k =
      (b^(h+1)*l+b^k*e+b*wordCode b (k-1) a)%H := by
  have hHbig:h < H:=by
    have hP:2 ≤ b^(h+1):=by
      have I:=Nat.pow_le_pow_right (by omega:0 < b) (show 1 ≤ h+1 by omega)
      exact (show 2 ≤ b by omega).trans (by simpa only[pow_one] using I)
    have E:=Nat.mul_le_mul_right K hP
    rw[hH]
    omega
  induction k generalizing i a e with
  | zero=>omega
  | succ k ih=>
    by_cases hz:k=0
    · subst k
      have hA:a=0:=by simpa using ha
      subst a
      have hI:i+1=h:=by omega
      simp only[Nat.succ_eq_add_one,Nat.zero_add,rumorSeq,zero_mul,zero_add,pow_one,
        Nat.add_sub_cancel,wordCode,Nat.sub_self,mul_zero,add_zero] at *
      rw[show 1+(H-1)=H by omega,←hI,pow_succ b (i+1)]
      ring_nf
    have hk0:0 < k:=by omega
    let P:=b^(k-1)
    let q:=a/P
    let a':=a%P
    let e':=b*e+q*k
    have hP:0 < P:=pow_pos (by omega) _
    have hA':a' < P:=Nat.mod_lt _ hP
    have hA: a=P*q+a':=by
      have E:=Nat.mod_add_div a P
      dsimp[q,a'];omega
    have hq:q < b:=by
      apply (Nat.div_lt_iff_lt_mul hP).mpr
      change a<b*P
      rw[show b*P=b^k by dsimp[P];rw[←pow_succ',show k-1+1=k by omega]]
      simpa using ha
    have hI:i+1+k=h:=by omega
    have hQ: q*k ≤ (b-1)*h:=Nat.mul_le_mul (by omega) (by omega)
    have hE1:=Nat.mul_le_mul_left b he
    have hE2:e'+h ≤ h*b^(i+1):=by
      dsimp[e'];rw[pow_succ b i]
      have hB:b-1+1=b:=Nat.sub_add_cancel (by omega)
      have hB':=(congrArg (fun x:ℕ=>x*h) hB)
      nlinarith only[hE1,hQ,hB']
    have hHP:b^(i+3)*K*P=H:=by
      dsimp[P];rw[hH, mul_comm (b^(i+3)*K) (b^(k-1)),←mul_assoc,←pow_add]
      congr 2
      omega
    have hY1:=Nat.mul_le_mul_left (b^(i+3)*K) (show a'+1 ≤ P by omega)
    have hY2:b^(i+3)*K*(a'+1) ≤ H:=hY1.trans_eq hHP
    have hL1:=Nat.mul_lt_mul_of_pos_left hl (pow_pos (by omega:0 < b) (i+2))
    have hErr:e'+k ≤ b^(i+2)*K:=by
      have J:=Nat.mul_le_mul_right (b^(i+1)) hK
      have L:b^(i+1)*K ≤ b^(i+2)*K:=by
        calc
          b^(i+1)*K ≤ b*(b^(i+1)*K):=by
            simpa only[one_mul] using Nat.mul_le_mul_right (b^(i+1)*K) (show 1 ≤ b by omega)
          _=b^(i+2)*K:=by
            rw[show i+2=i+1+1 by omega,pow_succ b (i+1)]
            ring
      have J':h*b^(i+1)≤b^(i+1)*K:=by simpa only[mul_comm K (b^(i+1))] using J
      exact (show e'+k ≤ h*b^(i+1) by omega).trans (J'.trans L)
    have h2:2*b^(i+2)*K ≤ b^(i+3)*K:=by
      calc
        2*b^(i+2)*K ≤ b*(b^(i+2)*K):=by
          rw[mul_assoc]
          exact Nat.mul_le_mul_right _ (show 2 ≤ b by omega)
        _=b^(i+3)*K:=by rw[show i+3=i+2+1 by omega,pow_succ b (i+2)];ring
    have hBound:b^(i+3)*K*a'+b^(i+2)*l+e' < H-k:=by
      have J:b^(i+3)*K*a'+b^(i+2)*l+e'+k < H:=by nlinarith only[hY2,hL1,hErr,h2]
      omega
    have hStepEq:b*(b^(i+2)*K*a+b^(i+1)*l+e)=
        q*(H-k)+(b^(i+3)*K*a'+b^(i+2)*l+e'):=by
      have pow1:b^(i+2)=b^(i+1)*b:=by rw[show i+2=i+1+1 by omega,pow_succ]
      have pow2:b^(i+3)=b^(i+2)*b:=by rw[show i+3=i+2+1 by omega,pow_succ]
      have hStepBase:b*(b^(i+2)*K*a+b^(i+1)*l+e)=
          b^(i+3)*K*a+b^(i+2)*l+b*e:=by rw[pow2,pow1];ring
      have hSplit:b^(i+3)*K*a=b^(i+3)*K*a'+H*q:=by
        calc
          b^(i+3)*K*a=b^(i+3)*K*a'+(b^(i+3)*K*P)*q:=by rw[hA];ring
          _=_:=by rw[hHP]
      have hSub:H-k+k=H:=Nat.sub_add_cancel (by omega)
      have hSubQ:=congrArg (fun z:ℕ=>q*z) hSub
      rw[hStepBase,hSplit]
      dsimp[e']
      nlinarith only[hSubQ]
    have hStep:b*(b^(i+2)*K*a+b^(i+1)*l+e)%(H-(k+1)+1)=
        b^(i+3)*K*a'+b^(i+2)*l+e':=by
      rw[show H-(k+1)+1=H-k by omega,hStepEq,
        Nat.mul_comm q (H-k),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hBound]
    have hShift:=shifted_one157 b (H-(k+1)) (b^(i+2)*K*a+b^(i+1)*l+e) k
    rw[show H-(k+1)+1=H-k by omega] at hShift
    -- use the original version to rewrite the first-step residue
    have hShift':rumorSeq b (H-k) (b^(i+3)*K*a'+b^(i+2)*l+e') k=
        rumorSeq b (H-(k+1)) (b^(i+2)*K*a+b^(i+1)*l+e) (k+1):=by
      have E:=shifted_one157 b (H-(k+1)) (b^(i+2)*K*a+b^(i+1)*l+e) k
      rw[hStep,show H-(k+1)+1=H-k by omega,show 1+k=k+1 by omega] at E
      exact E
    have hCode:wordCode b ((k+1)-1) a=wordCode b (k-1) a'+q*k*b^(k-1):=by
      rw[show (k+1)-1=k by omega,show k=k-1+1 by omega,wordCode]
      dsimp[a',q,P]
    rw[←hShift']
    have hRec:=ih hk0 (i+1) a' e' hI hA' hE2
    -- i+1+2 and i+3 coincide by arithmetic
    rw[show i+1+2=i+3 by omega,show i+1+1=i+2 by omega] at hRec
    rw[hRec,hCode]
    congr 1
    dsimp[e']
    rw[pow_succ b k,show b^k=b^(k-1)*b by rw[←pow_succ,show k-1+1=k by omega]]
    ring

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private def wordResidues (b h:ℕ):Finset ℕ:=
    (Finset.range (b^(h-1))).image (fun a=>wordCode b (h-1) a % b^h)

private def terminalGrid (b h K:ℕ):Finset ℕ:=
    ((Finset.range K).product (wordResidues b h)).image (fun z=>b*(b^h*z.1+z.2))

private theorem residue_bound157 (b h r:ℕ) (hb:0 < b) (hr:r∈wordResidues b h):
    r < b^h := by
  obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hr
  exact Nat.mod_lt _ (pow_pos hb _)

/-- The grid contains exactly K lifts of each attainable weighted
word residue; it counts actual states, not histories. -/
theorem grid_card157 (b h K:ℕ) (hb:0 < b):
    (terminalGrid b h K).card=K*(wordResidues b h).card := by
  unfold terminalGrid
  rw[Finset.card_image_of_injOn]
  · change ((Finset.range K) ×ˢ wordResidues b h).card=K*(wordResidues b h).card
    rw[Finset.card_product,Finset.card_range]
  intro z hz w hw hEq
  have E:b^h*z.1+z.2=b^h*w.1+w.2:=Nat.eq_of_mul_eq_mul_left hb hEq
  have hz2:=residue_bound157 b h z.2 hb (Finset.mem_product.mp hz).2
  have hw2:=residue_bound157 b h w.2 hb (Finset.mem_product.mp hw).2
  have h2:=congrArg (fun x:ℕ=>x%b^h) E
  rw[Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hz2,Nat.mod_eq_of_lt hw2] at h2
  have h1:z.1=w.1:=Nat.eq_of_mul_eq_mul_left (pow_pos hb h) (by omega)
  exact Prod.ext h1 h2

private theorem grid_bound157 (b h K z:ℕ) (hb:0 < b) (hz:z∈terminalGrid b h K):
    z < b^(h+1)*K := by
  obtain ⟨⟨j,r⟩,hj,rfl⟩:=Finset.mem_image.mp hz
  have hj':j < K:=Finset.mem_range.mp (Finset.mem_product.mp hj).1
  have hr:=residue_bound157 b h r hb (Finset.mem_product.mp hj).2
  have H:=Nat.mul_le_mul_right (b^h) (show j+1 ≤ K by omega)
  have L:b^h*j+r < b^h*K:=by nlinarith only[H,hr]
  have E:=Nat.mul_lt_mul_of_pos_left L hb
  rw[pow_succ]
  nlinarith only[E]

private theorem zero_mem_grid157 (b h K:ℕ) (hb:0 < b) (hK:0 < K):
    0∈terminalGrid b h K := by
  have h0:∀ k,wordCode b k 0=0:=by
    intro k;induction k with
    | zero=>rfl
    | succ k ih=>simp[wordCode,ih]
  have hR:0∈wordResidues b h:=by
    apply Finset.mem_image.mpr
    exact ⟨0,Finset.mem_range.mpr (pow_pos hb _),by simp[h0]⟩
  apply Finset.mem_image.mpr
  exact ⟨(0,0),Finset.mem_product.mpr ⟨Finset.mem_range.mpr hK,hR⟩,by simp⟩

private theorem grid_from_word157 (b h K t a:ℕ)
    (hb:0 < b) (hK:0 < K) (ha:a < b^(h-1)):
    (b^(h+1)*t+b*wordCode b (h-1) a)%(b^(h+1)*K)∈terminalGrid b h K := by
  let P:=b^h
  let c:=wordCode b (h-1) a
  let z:=(P*t+c)%(P*K)
  let j:=z/P
  let r:=z%P
  have hP:0 < P:=pow_pos hb _
  have hZ:z < P*K:=Nat.mod_lt _ (Nat.mul_pos hP hK)
  have hJ:j < K:=by
    apply (Nat.div_lt_iff_lt_mul hP).mpr
    simpa only[mul_comm K P] using hZ
  have hR:r=c%P:=by
    dsimp[r,z]
    rw[Nat.mod_mod_of_dvd _ (dvd_mul_right P K),Nat.mul_add_mod_self_left]
  have hrMem:r∈wordResidues b h:=by
    apply Finset.mem_image.mpr
    exact ⟨a,Finset.mem_range.mpr ha,hR.symm⟩
  have hZeq:P*j+r=z:=by
    have H:=Nat.mod_add_div z P
    dsimp[j,r];omega
  have hPow:b^(h+1)=b*P:=by dsimp[P];rw[pow_succ']
  rw[hPow]
  change ((b*P)*t+b*c)%((b*P)*K)∈terminalGrid b h K
  rw[show b*P*t+b*c=b*(P*t+c) by ring,show b*P*K=b*(P*K) by ring,Nat.mul_mod_mul_left]
  change b*z∈terminalGrid b h K
  exact Finset.mem_image.mpr ⟨(j,r),Finset.mem_product.mpr ⟨Finset.mem_range.mpr hJ,hrMem⟩,
    by change b*(P*j+r)=b*z;rw[hZeq]⟩

private theorem lift_residue157 (P K c j:ℕ) (hP:0 < P) (hK:0 < K) (hj:j < K):
    ∃ l<K,(P*l+c)%(P*K)=P*j+c%P := by
  let d:=(c/P)%K
  let l:=if d≤j then j-d else j+K-d
  have hd:d < K:=Nat.mod_lt _ hK
  have hl:l < K:=by dsimp[l];split_ifs <;> omega
  have hL:(l+d)%K=j:=by
    dsimp[l];split_ifs with h
    · rw[show j-d+d=j by omega,Nat.mod_eq_of_lt hj]
    · rw[show j+K-d+d=j+K by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
  have hL':(l+c/P)%K=j:=by
    rw[Nat.add_mod,Nat.mod_eq_of_lt hl]
    exact hL
  let v:=(l+c/P)/K
  have hV:K*v+j=l+c/P:=by
    have H:=Nat.mod_add_div (l+c/P) K
    rw[hL'] at H
    dsimp[v];omega
  have hC:P*(c/P)+c%P=c:=by
    have H:=Nat.mod_add_div c P
    omega
  have hR:c%P < P:=Nat.mod_lt _ hP
  have hB:P*j+c%P < P*K:=by
    have H:=Nat.mul_le_mul_right P (show j+1≤K by omega)
    nlinarith only[H,hR]
  refine ⟨l,hl,?_⟩
  have E:P*l+c=(P*K)*v+(P*j+c%P):=by
    have J:=congrArg (fun z:ℕ=>P*z) hV
    nlinarith only[J,hC]
  rw[E,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hB]

/-- Every grid point has an actual predecessor divisible by b in the
aligned earlier layer; this is the saturation direction. -/
theorem actual_grid157 (b h K:ℕ) (hb:1 < b) (hh:0 < h) (hK:h ≤ K) :
    let H:=b^(h+1)*K
    (Finset.range ((H-h)/b)).image (fun t=>rumorSeq b (H-h) (b*t) h)=
      terminalGrid b h K := by
  -- Divisibility of the earlier layer is not needed for this equality
  -- if the chosen predecessor has a full b-unit margin.
  let H:=b^(h+1)*K
  have hK0:0 < K:=by omega
  have hP:0 < b^h:=pow_pos (by omega) _
  have hHbig:h < H:=by
    have I:=Nat.pow_le_pow_right (by omega:0 < b) (show 1 ≤ h+1 by omega)
    have J:2 ≤ b^(h+1):=(show 2≤b by omega).trans (by simpa only[pow_one] using I)
    have E:=Nat.mul_le_mul_right K J
    dsimp[H];omega
  change (Finset.range ((H-h)/b)).image (fun t=>rumorSeq b (H-h) (b*t) h)=terminalGrid b h K
  ext z
  constructor
  · intro hz
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hz
    have ht':t < (H-h)/b:=Finset.mem_range.mp ht
    have hx:b*t < H-h:=by
      have J:=Nat.mul_lt_mul_of_pos_left ht' (by omega:0 < b)
      have V:=Nat.div_mul_le_self (H-h) b
      nlinarith only[J,V]
    obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (show h≠0 by omega)
    obtain ⟨a,ha,hA⟩:=word_upper157 b (H-h) (b*t) k hb (by omega) hx
    have hF:(H-h)+k+1=H:=by omega
    rw[hF,show k+1=h by omega] at hA
    rw[hA]
    have hCode:k=h-1:=by omega
    rw[hCode,show b^h*(b*t)=b^(h+1)*t by rw[pow_succ];ring]
    exact grid_from_word157 b h K t a (by omega) hK0 (by simpa only[←hCode] using ha)
  · intro hz
    obtain ⟨⟨j,r⟩,hj,rfl⟩:=Finset.mem_image.mp hz
    have hj':j<K:=Finset.mem_range.mp (Finset.mem_product.mp hj).1
    obtain ⟨a,ha,hR⟩:=Finset.mem_image.mp (Finset.mem_product.mp hj).2
    have ha':a<b^(h-1):=Finset.mem_range.mp ha
    obtain ⟨l,hl,hL⟩:=lift_residue157 (b^h) K (wordCode b (h-1) a) j hP hK0 hj'
    let t:=a*b*K+l
    have hA:=Nat.mul_le_mul_left (b^2*K) (show a+1≤b^(h-1) by omega)
    have hPow:b^2*K*b^(h-1)=H:=by
      dsimp[H];rw[mul_right_comm,←pow_add,show 2+(h-1)=h+1 by omega]
    have hA':b^2*K*(a+1)≤H:=hA.trans_eq hPow
    have hL1:=Nat.mul_lt_mul_of_pos_left hl (by omega:0<b)
    have hL2:b*K+K≤b^2*K:=by
      have I:b+1≤b^2:=by
        have J:=Nat.mul_le_mul_right b (show 2≤b by omega)
        nlinarith only[J,hb]
      nlinarith only[Nat.mul_le_mul_right K I]
    have hMargin:b*t+h+b≤H:=by
      have hl' : l+1≤K:=by omega
      have E:=Nat.mul_le_mul_left b hl'
      dsimp[t]
      nlinarith only[hA',hL2,E,hK]
    have ht:t<(H-h)/b:=by
      -- Need the floor, so use a full b-unit margin.
      have J:b*(t+1)≤H-h:=by
        have E:H-h+h=H:=Nat.sub_add_cancel (by omega)
        nlinarith only[E,hMargin]
      have I: t+1≤(H-h)/b:=(Nat.le_div_iff_mul_le (by omega:0<b)).mpr (by nlinarith only[J])
      omega
    have hC:=coupled157 b h K H hb hh hK rfl h hh 0 a l 0 (by omega) ha' hl (by simp)
    simp only[zero_add,zero_mul,mul_zero,add_zero,pow_one] at hC
    -- normalize the final congruence using the exact lift
    have hCodeEq: (b^(h+1)*l+b*wordCode b (h-1) a)%H=b*(b^h*j+r):=by
      dsimp[H]
      rw[show b^(h+1)=b*b^h by rw[pow_succ']]
      rw[show b*b^h*l+b*wordCode b (h-1) a=b*(b^h*l+wordCode b (h-1) a) by ring,
        show b*b^h*K=b*(b^h*K) by ring,Nat.mul_mod_mul_left,hL,hR]
    rw[hCodeEq] at hC
    exact Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr ht,by
      dsimp[t]
      convert hC using 1 <;> ring⟩

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private theorem reach_suffix157 (b M a h:ℕ):
    reach b M (a+h)=(reach b M a).image (fun x=>rumorSeq b (M+a) x h) := by
  induction h with
  | zero=>simp[rumorSeq]
  | succ h ih=>
    rw[show a+(h+1)=a+h+1 by omega,reach,ih,Finset.image_image]
    congr 1
    funext x
    change b*rumorSeq b (M+a) x h%(M+(a+h)+1)=
      b*rumorSeq b (M+a) x h%(h+1+(M+a))
    rw[show M+(a+h)+1=h+1+(M+a) by omega]

private theorem last_singular_subset157 (b U:ℕ) (hb:1 < b) (hU:b < U)
    (hd:b∣U):
    reach b (U-b) b⊆(Finset.range (U/b)).image (fun t=>b*t) := by
  let Q:=U/b
  have hQ:0 < Q:=Nat.div_pos (by omega) (by omega)
  have hEQ:b*Q=U:=Nat.mul_div_cancel' hd
  have E:reach b (U-b) b=(reach b (U-b) (b-1)).image (fun x=>b*x%U):=by
    calc
      reach b (U-b) b=reach b (U-b) (b-1+1):=by rw[Nat.sub_add_cancel (by omega:1≤b)]
      _=_:=by
        rw[reach]
        congr 1
        funext x
        rw[show (U-b)+(b-1)+1=U by omega]
  rw[E]
  intro z hz
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
  have E':b*x%U=b*(x%Q):=by rw[←hEQ,Nat.mul_mod_mul_left]
  rw[E']
  exact Finset.mem_image.mpr ⟨x%Q,Finset.mem_range.mpr (Nat.mod_lt _ hQ),rfl⟩

private theorem last_singular_full157 (b U:ℕ) (hb:b.Prime) (hU:b < U)
    (hd:b∣U) (he:¬(b=2 ∧ U=4)):
    reach b (U-b) b=(Finset.range (U/b)).image (fun t=>b*t) := by
  apply Finset.eq_of_subset_of_card_le (last_singular_subset157 b U hb.one_lt hU hd)
  rw[prime_image_card b U hb hU he,Finset.card_image_of_injective]
  · simp
  · intro x y heq
    exact Nat.eq_of_mul_eq_mul_left hb.pos heq

/-- All bases have an exact grid upper bound after one preceding
singular block and h subsequent moving-modulus steps. -/
theorem aligned_image_subset157 (b h K:ℕ) (hb:1 < b) (hh:0 < h) (hK:h≤K)
    (hd:b∣h) (hU:b < b^(h+1)*K-h):
    let H:=b^(h+1)*K
    reach b (H-h-b) (b+h)⊆terminalGrid b h K := by
  let H:=b^(h+1)*K
  let U:=H-h
  have hDivH:b∣H:=by
    dsimp[H];rw[pow_succ'];exact dvd_mul_of_dvd_left (dvd_mul_right b (b^h)) K
  have hDivU:b∣U:=Nat.dvd_sub hDivH hd
  change b < U at hU
  change reach b (U-b) (b+h)⊆terminalGrid b h K
  rw[reach_suffix157,show U-b+b=U by omega]
  have S:=Finset.image_subset_image (f:=fun x=>rumorSeq b U x h)
    (last_singular_subset157 b U hb hU hDivU)
  rw[Finset.image_image] at S
  change _⊆(Finset.range (U/b)).image (fun t=>rumorSeq b U (b*t) h) at S
  exact S.trans (actual_grid157 b h K hb hh hK).le

/-- For prime bases outside the unique small first-block exception,
the whole grid is the actual forward image, with no spurious histories. -/
theorem aligned_image_exact157 (b h K:ℕ) (hb:b.Prime) (hh:0 < h) (hK:h≤K)
    (hd:b∣h) (hU:b < b^(h+1)*K-h) (he:¬(b=2 ∧ b^(h+1)*K-h=4)):
    let H:=b^(h+1)*K
    reach b (H-h-b) (b+h)=terminalGrid b h K := by
  let H:=b^(h+1)*K
  let U:=H-h
  have hDivH:b∣H:=by
    dsimp[H];rw[pow_succ'];exact dvd_mul_of_dvd_left (dvd_mul_right b (b^h)) K
  have hDivU:b∣U:=Nat.dvd_sub hDivH hd
  change b < U at hU
  change ¬(b=2 ∧ U=4) at he
  change reach b (U-b) (b+h)=terminalGrid b h K
  rw[reach_suffix157,show U-b+b=U by omega,last_singular_full157 b U hb hU hDivU he,
    Finset.image_image]
  exact actual_grid157 b h K hb.one_lt hh hK

/-- Exact cardinality for prime-base aligned blocks. -/
theorem aligned_image_card157 (b h K:ℕ) (hb:b.Prime) (hh:0 < h) (hK:h≤K)
    (hd:b∣h) (hU:b < b^(h+1)*K-h) (he:¬(b=2 ∧ b^(h+1)*K-h=4)):
    let H:=b^(h+1)*K
    (reach b (H-h-b) (b+h)).card=K*(wordResidues b h).card := by
  dsimp only
  rw[aligned_image_exact157 b h K hb hh hK hd hU he,grid_card157 b h K hb.pos]

private def positiveGrid157 (b h K:ℕ):Finset ℕ:=(terminalGrid b h K).erase 0

/-- A late aligned layer has exactly this many positive target states
in the grid, for prime or composite base. -/
theorem positive_grid_card157 (b h K:ℕ) (hb:0 < b) (hK:0 < K):
    (positiveGrid157 b h K).card=K*(wordResidues b h).card-1 := by
  rw[positiveGrid157,Finset.card_erase_of_mem (zero_mem_grid157 b h K hb hK),
    grid_card157 b h K hb]

/-- Every starting orbit meets the corresponding exact target grid at
a sufficiently late aligned layer, or has already reached zero. -/
theorem grid_orbit157 (b n z0 h K:ℕ) (hb:1 < b) (hn:0 < n) (hh:0 < h) (hK:h≤K)
    (hd:b∣h) (hLate:n+h+b+1≤b^(h+1)*K):
    let H:=b^(h+1)*K
    let x:=rumorSeq b n z0 (H-n)
    x=0 ∨ x∈positiveGrid157 b h K := by
  let H:=b^(h+1)*K
  let off:=H-h-b-n
  let x:=rumorSeq b n z0 off
  let y:=rumorSeq b n z0 (H-n)
  change n+h+b+1≤H at hLate
  have ho:0 < off:=by dsimp[off];omega
  have hnOff:n+off=H-h-b:=by dsimp[off];omega
  have hT:off+(b+h)=H-n:=by dsimp[off];omega
  have hx:x < H-h-b:=by
    obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (show off≠0 by omega)
    dsimp[x]
    rw[hj,rumorSeq]
    have E:=Nat.mod_lt (b*rumorSeq b n z0 j) (show 0<j+1+n by omega)
    omega
  have hY:rumorSeq b (H-h-b) x (b+h)=y:=by
    rw[←hnOff]
    dsimp[x,y]
    rw[shifted155,hT]
  have hMem:y∈reach b (H-h-b) (b+h):=by
    rw[reach_eq]
    exact Finset.mem_image.mpr ⟨x,Finset.mem_range.mpr hx,hY⟩
  have hU:b < H-h:=by omega
  have hGrid:=aligned_image_subset157 b h K hb hh hK hd hU hMem
  change y=0 ∨ y∈positiveGrid157 b h K
  by_cases hz:y=0
  · exact Or.inl hz
  · exact Or.inr (Finset.mem_erase.mpr ⟨hz,hGrid⟩)

/-- At any one such late checkpoint it suffices to terminate the
positive grid states. -/
theorem grid_terminate157 (b n z0 h K:ℕ) (hb:1 < b) (hn:0 < n) (hh:0 < h)
    (hK:h≤K) (hd:b∣h) (hLate:n+h+b+1≤b^(h+1)*K)
    (hTarget:∀ t∈positiveGrid157 b h K,∃ k,rumorSeq b (b^(h+1)*K) t k=0):
    ∃ k,rumorSeq b n z0 k=0 := by
  let H:=b^(h+1)*K
  rcases grid_orbit157 b n z0 h K hb hn hh hK hd hLate with h|h
  · exact ⟨H-n,h⟩
  · obtain ⟨k,hk⟩:=hTarget _ h
    have Q:=shifted155 b n z0 (H-n) k
    rw[show n+(H-n)=H by dsimp[H];omega] at Q
    exact ⟨H-n+k,Q.symm.trans hk⟩

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- For word lengths strictly below a prime base, the weighted base-b
digits are triangular with nonzero diagonal modulo b. -/
theorem code_inj157 (b k a a':ℕ) (hb:b.Prime) (hk:k < b)
    (ha:a < b^k) (ha':a' < b^k)
    (hEq:wordCode b k a ≡ wordCode b k a' [MOD b^k]):a=a' := by
  induction k generalizing a a' with
  | zero=>simp at ha ha';omega
  | succ k ih=>
    let P:=b^k
    let r:=a%P
    let r':=a'%P
    let q:=a/P
    let q':=a'/P
    have hP:0 < P:=pow_pos hb.pos _
    have hr:r < P:=Nat.mod_lt _ hP
    have hr':r' < P:=Nat.mod_lt _ hP
    have hq:q < b:=by
      apply (Nat.div_lt_iff_lt_mul hP).mpr
      simpa only[P,pow_succ'] using ha
    have hq':q' < b:=by
      apply (Nat.div_lt_iff_lt_mul hP).mpr
      simpa only[P,pow_succ'] using ha'
    have hEq0:=hEq.of_dvd (show b^k∣b^(k+1) by rw[pow_succ];exact dvd_mul_right _ _)
    change wordCode b (k+1) a ≡ wordCode b (k+1) a' [MOD P] at hEq0
    rw[wordCode,wordCode] at hEq0
    change (wordCode b k r+q*(k+1)*P)%P=(wordCode b k r'+q'*(k+1)*P)%P at hEq0
    rw[mul_comm (q*(k+1)) P,mul_comm (q'*(k+1)) P,
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at hEq0
    have hR:r=r':=ih r r' (by omega) hr hr' hEq0
    rw[wordCode,wordCode] at hEq
    change wordCode b k r+q*(k+1)*P ≡ wordCode b k r'+q'*(k+1)*P [MOD b^(k+1)] at hEq
    rw[hR] at hEq
    have Q:=Nat.ModEq.add_left_cancel' _ hEq
    rw[pow_succ',show b^k=P by rfl] at Q
    have hQ:=Nat.ModEq.mul_right_cancel' hP.ne' Q
    have hC:b.Coprime (k+1):=hb.coprime_iff_not_dvd.mpr (fun H=>by
      have E:=Nat.le_of_dvd (show 0<k+1 by omega) H
      omega)
    rw[mul_comm q (k+1),mul_comm q' (k+1)] at hQ
    have hQeq:q=q':=(Nat.ModEq.cancel_left_of_coprime hC hQ).eq_of_lt_of_lt hq hq'
    have E:=Nat.mod_add_div a P
    have E':=Nat.mod_add_div a' P
    change r+P*q=a at E
    change r'+P*q'=a' at E'
    rw[hR,hQeq] at E
    exact E.symm.trans E'

/-- For h≤b the relaxed residue set has exactly b^(h−1) states. -/
theorem short_residue_card157 (b h:ℕ) (hb:b.Prime) (hh:0 < h) (hle:h≤b):
    (wordResidues b h).card=b^(h-1) := by
  unfold wordResidues
  rw[Finset.card_image_of_injOn,Finset.card_range]
  intro a ha a' ha' hEq
  have E:wordCode b (h-1) a ≡ wordCode b (h-1) a' [MOD b^(h-1)]:=
    (show wordCode b (h-1) a ≡ wordCode b (h-1) a' [MOD b^h] from hEq).of_dvd
      (pow_dvd_pow b (Nat.sub_le _ _))
  exact code_inj157 b (h-1) a a' hb (by omega) (Finset.mem_range.mp ha) (Finset.mem_range.mp ha') E

/-- Two consecutive full prime blocks have exactly H/b² states at
H=b^(b+1)*K, for K at least the base. -/
theorem two_prime_block_card157 (b K:ℕ) (hb:b.Prime) (hK:b≤K):
    let H:=b^(b+1)*K
    (reach b (H-b-b) (b+b)).card=K*b^(b-1) := by
  have hB:=hb.two_le
  have hPower:b^3≤b^(b+1):=Nat.pow_le_pow_right hb.pos (by omega)
  have h1:=Nat.mul_le_mul_right K hPower
  have h2:8≤b^3:=by
    exact Nat.pow_le_pow_left (by omega:2≤b) 3
  have h3:=Nat.mul_le_mul_right K h2
  have hU:b<b^(b+1)*K-b:=by
    have h4:=Nat.mul_le_mul_left 8 hK
    omega
  have hEx:¬(b=2 ∧ b^(b+1)*K-b=4):=by
    rintro ⟨rfl,h⟩
    norm_num at h
    omega
  dsimp only
  rw[aligned_image_card157 b b K hb hb.pos hK (dvd_refl _) hU hEx,
    short_residue_card157 b b hb hb.pos le_rfl]

/- Concrete kernel-checkable checkpoints, obtained from the exact
general formula instead of enumerating the growing layer itself. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binary_residue_counts157 :
    (wordResidues 2 2).card=2 ∧ (wordResidues 2 4).card=6 ∧
    (wordResidues 2 6).card=24 ∧ (wordResidues 2 8).card=80 ∧
    (wordResidues 2 10).card=210 := by decide

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- If b divides k, the coefficient k*b^(k−1) vanishes modulo b^k.
Every higher coefficient is also zero modulo b^k. Thus a long word
projects exactly to its shorter weighted word, not an arbitrary loose
set of residues. -/
theorem code_trunc157 (b k l a:ℕ) (hb:0  <  b) (hk:0  <  k) (hd:b ∣ k)
    (hkl:k-1 ≤ l) (ha:a  <  b^l):
    wordCode b l a ≡ wordCode b (k-1) (a%b^(k-1)) [MOD b^k] := by
  induction l generalizing a with
  | zero=>
    have h:k=1:=by omega
    subst k
    simp[wordCode,Nat.ModEq]
  | succ l ih=>
    by_cases hEq: k-1=l+1
    · have hA:a%b^(k-1)=a:=Nat.mod_eq_of_lt (by rwa[hEq])
      rw[hEq] at hA ⊢
      rw[hA]
    have hLe:k-1 ≤ l:=by omega
    let P:=b^l
    let r:=a%P
    let q:=a / P
    have hP:0  <  P:=pow_pos hb _
    have hr:r  <  P:=Nat.mod_lt _ hP
    have hI:=ih r hLe hr
    have hR:r%b^(k-1)=a%b^(k-1):=by
      dsimp[r,P]
      rw[Nat.mod_mod_of_dvd _ (pow_dvd_pow b hLe)]
    rw[hR] at hI
    have hTerm:b^k ∣ q*(l+1)*P:=by
      by_cases hL:k ≤ l
      · exact dvd_mul_of_dvd_right (pow_dvd_pow b hL) _
      · have hkEq:l+1=k:=by omega
        have hK:l=k-1:=by omega
        obtain ⟨d,hD⟩:=hd
        have hD':q*(l+1)*P=b^k*(q*d):=by
          dsimp[P]
          rw[show b^k=b^(k-1)*b by rw[←pow_succ,show k-1+1=k by omega],hkEq,hK,hD]
          ring
        exact ⟨q*d,hD'⟩
    rw[wordCode]
    change wordCode b l r+q*(l+1)*P ≡ wordCode b (k-1) (a%b^(k-1)) [MOD b^k]
    have hZ:q*(l+1)*P≡0 [MOD b^k]:=by
      change (q*(l+1)*P) % b^k = 0 % b^k
      simp [Nat.mod_eq_zero_of_dvd hTerm]
    exact (hI.add hZ).trans (by rw[add_zero])

/-- The residue sets at all aligned shorter lengths are exact
projections of the longer residue set. Both inclusions hold. -/
theorem residue_projection157 (b h k:ℕ) (hb:0  <  b) (hk:0  <  k) (hd:b ∣ k)
    (hle:k ≤ h):
    (wordResidues b h).image (fun x=>x%b^k)=wordResidues b k := by
  have H:k-1 ≤ h-1:=by omega
  have hPow:b^k ∣ b^h:=pow_dvd_pow b hle
  have hB:b^(k-1) ≤ b^(h-1):=Nat.pow_le_pow_right hb H
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hz
    have hA:=Finset.mem_range.mp ha
    rw[Nat.mod_mod_of_dvd _ hPow]
    have Eq:=code_trunc157 b k (h-1) a hb hk hd H hA
    exact Finset.mem_image.mpr ⟨a%b^(k-1),Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hb _)),Eq.symm⟩
  · intro hx
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
    have hA:=Finset.mem_range.mp ha
    have hA':a < b^(h-1):=hA.trans_le hB
    let z:=wordCode b (h-1) a%b^h
    have hz:z ∈ wordResidues b h:=Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr hA',rfl⟩
    refine Finset.mem_image.mpr ⟨z,hz,?_⟩
    dsimp[z]
    rw[Nat.mod_mod_of_dvd _ hPow]
    have Eq:=code_trunc157 b k (h-1) a hb hk hd H hA'
    rwa[Nat.mod_eq_of_lt hA] at Eq

/-- Adding more history cannot increase the density of reachable
weighted residues when the shorter length is divisible by the base. -/
theorem residue_density157 (b h k:ℕ) (hb:0  <  b) (hk:0  <  k) (hd:b ∣ k) (hle:k ≤ h):
    (wordResidues b h).card ≤ b^(h-k)*(wordResidues b k).card := by
  let S:=((Finset.range (b^(h-k))).product (wordResidues b k)).image
    (fun z=>b^k*z.1+z.2)
  have hP:0  <  b^k:=pow_pos hb _
  have sub:wordResidues b h⊆S:=by
    intro x hx
    have hX:=residue_bound157 b h x hb hx
    let j:=x / b^k
    let r:=x%b^k
    have hR:r ∈ wordResidues b k:=by
      rw[←residue_projection157 b h k hb hk hd hle]
      exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
    have hJ:j  <  b^(h-k):=by
      apply (Nat.div_lt_iff_lt_mul hP).mpr
      rw[←pow_add,show h-k+k=h by omega]
      exact hX
    have E:b^k*j+r=x:=by
      have I:=Nat.mod_add_div x (b^k)
      dsimp[j,r];omega
    exact Finset.mem_image.mpr ⟨(j,r),Finset.mem_product.mpr ⟨Finset.mem_range.mpr hJ,hR⟩,E⟩
  have HS:S.card ≤ b^(h-k)*(wordResidues b k).card:=by
    dsimp[S]
    apply Finset.card_image_le.trans
    change ((Finset.range (b^(h-k))) ×ˢ wordResidues b k).card ≤ _
    rw[Finset.card_product,Finset.card_range]
  exact (Finset.card_le_card sub).trans HS

/-- The ten-step binary word set is a universal density screen for
every longer aligned binary checkpoint. -/
theorem binary_residue_bound157 (h:ℕ) (hh:10 ≤ h):
    (wordResidues 2 h).card ≤ 210*2^(h-10) := by
  have H:=residue_density157 2 h 10 (by decide) (by decide) (by decide) hh
  rw[binary_residue_counts157.2.2.2.2,mul_comm (2^(h-10))] at H
  exact H

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private def wordFiber157 (b h r:ℕ):Finset ℕ:=
    (Finset.range (b^(h-1))).filter (fun a=>wordCode b (h-1) a%b^h=r)

private def actualFiber157 (b h K y:ℕ):Finset ℕ:=
    let H:=b^(h+1)*K
    (Finset.range ((H-h) / b)).filter (fun t=>rumorSeq b (H-h) (b*t) h=y)

/-- Each word has a canonical predecessor in a disjoint input interval,
for every lift of its residue. -/
theorem canonical_preimage157 (b h K a j r:ℕ) (hb:1 < b) (hh:0 < h) (hK:h ≤ K)
    (ha:a < b^(h-1)) (hj:j < K) (hr:wordCode b (h-1) a%b^h=r):
    ∃ t ∈ actualFiber157 b h K (b*(b^h*j+r)),
      a*b*K ≤ t ∧ t < a*b*K+K := by
  let H:=b^(h+1)*K
  have hK0:0 < K:=by omega
  have hP:0 < b^h:=pow_pos (by omega) _
  have hHbig:h < H:=by
    have I:=Nat.pow_le_pow_right (by omega:0 < b) (show 1 ≤ h+1 by omega)
    have J:2 ≤ b^(h+1):=(show 2 ≤ b by omega).trans (by simpa only[pow_one] using I)
    have E:=Nat.mul_le_mul_right K J
    dsimp[H];omega
  obtain ⟨l,hl,hL⟩:=lift_residue157 (b^h) K (wordCode b (h-1) a) j hP hK0 hj
  let t:=a*b*K+l
  have hA:=Nat.mul_le_mul_left (b^2*K) (show a+1 ≤ b^(h-1) by omega)
  have hPow:b^2*K*b^(h-1)=H:=by
    dsimp[H];rw[mul_right_comm,←pow_add,show 2+(h-1)=h+1 by omega]
  have hA':b^2*K*(a+1) ≤ H:=hA.trans_eq hPow
  have hL2:b*K+K ≤ b^2*K:=by
    have I:b+1 ≤ b^2:=by
      have J:=Nat.mul_le_mul_right b (show 2 ≤ b by omega)
      nlinarith only[J,hb]
    nlinarith only[Nat.mul_le_mul_right K I]
  have hMargin:b*t+h+b ≤ H:=by
    have E:=Nat.mul_le_mul_left b (show l+1 ≤ K by omega)
    dsimp[t]
    nlinarith only[hA',hL2,E,hK]
  have ht:t < (H-h) / b:=by
    have J:b*(t+1) ≤ H-h:=by
      have E:H-h+h=H:=Nat.sub_add_cancel (by omega)
      nlinarith only[E,hMargin]
    have I:t+1 ≤ (H-h) / b:=(Nat.le_div_iff_mul_le (by omega:0 < b)).mpr (by nlinarith only[J])
    omega
  have hC:=coupled157 b h K H hb hh hK rfl h hh 0 a l 0 (by omega) ha hl (by simp)
  simp only[zero_add,mul_zero,add_zero,pow_one] at hC
  have hCodeEq:(b^(h+1)*l+b*wordCode b (h-1) a)%H=b*(b^h*j+r):=by
    dsimp[H]
    rw[show b^(h+1)=b*b^h by rw[pow_succ']]
    rw[show b*b^h*l+b*wordCode b (h-1) a=b*(b^h*l+wordCode b (h-1) a) by ring,
      show b*b^h*K=b*(b^h*K) by ring,Nat.mul_mod_mul_left,hL,hr]
  rw[hCodeEq] at hC
  refine ⟨t,?_,by dsimp[t];omega,by dsimp[t];omega⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr ht,?_⟩
  dsimp[t,H] at *
  convert hC using 1 <;> ring

/-- Distinct quotient words in one relaxed congruence fiber yield
distinct actual predecessors at every aligned lift. The bound is
constructive and applies to all bases. -/
theorem actual_multiplicity_lower157 (b h K j r:ℕ)
    (hb:1 < b) (hh:0 < h) (hK:h ≤ K) (hj:j < K):
    (wordFiber157 b h r).card ≤ (actualFiber157 b h K (b*(b^h*j+r))).card := by
  classical
  have P (a:ℕ)(ha:a ∈ wordFiber157 b h r):
      ∃ t ∈ actualFiber157 b h K (b*(b^h*j+r)),
        a*b*K ≤ t ∧ t < a*b*K+K :=
    canonical_preimage157 b h K a j r hb hh hK
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1) hj (Finset.mem_filter.mp ha).2
  choose! f hf hL hU using P
  have hInj:Set.InjOn f (↑(wordFiber157 b h r)):=by
    intro a ha a' ha' hEq
    change a ∈ wordFiber157 b h r at ha
    change a' ∈ wordFiber157 b h r at ha'
    by_contra H
    rcases lt_or_gt_of_ne H with H|H
    · have hJ:=Nat.mul_le_mul_right (b*K) (show a+1 ≤ a' by omega)
      have hB:K ≤ b*K:=by simpa only[one_mul] using Nat.mul_le_mul_right K (show 1 ≤ b by omega)
      have hI:a*b*K+K ≤ a'*b*K:=by nlinarith only[hJ,hB]
      exact (lt_irrefl (f a)) ((hU a ha).trans_le (hI.trans (by simpa only[←hEq] using hL a' ha')))
    · have hJ:=Nat.mul_le_mul_right (b*K) (show a'+1 ≤ a by omega)
      have hB:K ≤ b*K:=by simpa only[one_mul] using Nat.mul_le_mul_right K (show 1 ≤ b by omega)
      have hI:a'*b*K+K ≤ a*b*K:=by nlinarith only[hJ,hB]
      exact (lt_irrefl (f a')) ((hU a' ha').trans_le (hI.trans (by simpa only[hEq] using hL a ha)))
  exact Finset.card_le_card_of_injOn f (fun a ha=>hf a ha) hInj

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- The actual first k quotient digits, encoded from most to least
significant digit. The final state is not reduced modulo the aligned
last layer here: retaining the exact affine identity is essential. -/
private def prefixWord159 (b:ℕ):ℕ→ℕ→ℕ→ℕ
  | 0, _, _ => 0
  | k+1, M, x => (b*x/(M+1))*b^k+prefixWord159 b k (M+1) (b*x%(M+1))

private theorem prefix_exact159 (b M x k:ℕ) (hb:1  <  b) (hx:x  <  M):
    let a:=prefixWord159 b k M x
    a  <  b^k ∧ rumorSeq b M x k  <  M+k ∧
      rumorSeq b M x k+(M+k+1)*a=b^k*x+wordCode b k a := by
  induction k generalizing M x with
  | zero => simp[prefixWord159,rumorSeq,wordCode,hx]
  | succ k ih => 
    let q:=b*x/(M+1)
    let y:=b*x%(M+1)
    let a:=prefixWord159 b k (M+1) y
    have hy:y  <  M+1:=Nat.mod_lt _ (by omega)
    have hq:q  <  b:=by
      apply (Nat.div_lt_iff_lt_mul (by omega:0  <  M+1)).mpr
      exact Nat.mul_lt_mul_of_pos_left (by omega:x  <  M+1) (by omega)
    obtain ⟨ha,hY,hE⟩:=ih (M+1) y hy
    change a  <  b^k at ha
    change rumorSeq b (M+1) y k+(M+1+k+1)*a=b^k*y+wordCode b k a at hE
    let A:=q*b^k+a
    have hA:A  <  b^(k+1):=by
      have H:=Nat.mul_le_mul_right (b^k) (show q+1 ≤ b by omega)
      dsimp[A];rw[pow_succ];nlinarith only[H,ha]
    have hShift:=shifted_one157 b M x k
    change rumorSeq b (M+1) y k=rumorSeq b M x (1+k) at hShift
    rw[show 1+k=k+1 by omega] at hShift
    have hC:=res_add_digit b k q a (by omega) ha
    change wordCode b (k+1) A=wordCode b k a+q*(k+1)*b^k at hC
    have hDy:y+(M+1)*q=b*x:=Nat.mod_add_div _ _
    have hPow:=congrArg (fun z:ℕ=>b^k*z) hDy
    change A  <  b^(k+1) ∧ rumorSeq b M x (k+1)  <  M+(k+1) ∧
      rumorSeq b M x (k+1)+(M+(k+1)+1)*A=b^(k+1)*x+wordCode b (k+1) A
    refine ⟨hA,?_,?_⟩
    · rw[←hShift];omega
    · rw[←hShift,hC,pow_succ]
      dsimp[A]
      nlinarith only[hE,hPow]

private theorem remainder_eq159 (P K t t' c:ℕ) (hP:0  <  P) (hK:0  <  K)
    (h:(P*t+c)%(P*K)=(P*t'+c)%(P*K)) : t%K=t'%K := by
  have h1:=Nat.mod_add_div (P*t+c) (P*K)
  have h2:=Nat.mod_add_div (P*t'+c) (P*K)
  rw[h] at h1
  have E:P*(t+K*((P*t'+c)/(P*K)))=P*(t'+K*((P*t+c)/(P*K))) := by
    nlinarith only[h1,h2]
  have E':t+K*((P*t'+c)/(P*K))=t'+K*((P*t+c)/(P*K)):=Nat.eq_of_mul_eq_mul_left hP E
  have J:=congrArg (fun z:ℕ=>z%K) E'
  simpa only[Nat.add_mul_mod_self_left] using J

private theorem aligned_prefix159 (b h K t:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K)
    (ht:t  <  (b^(h+1)*K-h)/b):
    let H:=b^(h+1)*K
    let M:=H-h
    let P:=b^h
    let a:=prefixWord159 b (h-1) M (b*t)
    let z:=rumorSeq b M (b*t) (h-1)
    a  <  b^(h-1) ∧ z  <  H-1 ∧ z+H*a=P*t+wordCode b (h-1) a ∧
      rumorSeq b M (b*t) h=b*((P*t+wordCode b (h-1) a)%(P*K)) := by
  let H:=b^(h+1)*K
  let M:=H-h
  let P:=b^h
  let a:=prefixWord159 b (h-1) M (b*t)
  let z:=rumorSeq b M (b*t) (h-1)
  have hX:b*t  <  M:=by
    have J:=Nat.mul_lt_mul_of_pos_left ht (by omega:0  <  b)
    have V:=Nat.div_mul_le_self (H-h) b
    dsimp[M];nlinarith only[J,V]
  have hH:h  <  H:=by dsimp[M] at hX;omega
  have hM:M+(h-1)=H-1:=by dsimp[M];omega
  obtain ⟨ha,hz,hE⟩:=prefix_exact159 b M (b*t) (h-1) hb hX
  change a  <  b^(h-1) at ha
  change z  <  M+(h-1) at hz
  change z+(M+(h-1)+1)*a=b^(h-1)*(b*t)+wordCode b (h-1) a at hE
  rw[hM,show H-1+1=H by omega,show b^(h-1)*(b*t)=P*t by dsimp[P];rw[show b^h=b^(h-1)*b by rw[←pow_succ,show h-1+1=h by omega]];ring] at hE
  refine ⟨ha,by simpa only[hM] using hz,hE,?_⟩
  have hF:rumorSeq b M (b*t) h=b*z%H:=by
    rw[show h=h-1+1 by omega,rumorSeq]
    change b*z%((h-1)+1+M)=b*z%H
    congr 1;dsimp[M];omega
  have hG:=congrArg (fun v:ℕ=>v%H) hE
  rw[Nat.add_mul_mod_self_left] at hG
  rw[hF]
  have hG':(P*t+wordCode b (h-1) a)%H=z%H:=hG.symm
  have E:b*z%H=b*(z%(P*K)):=by
    dsimp[H,P];rw[pow_succ',show b*b^h*K=b*(b^h*K) by ring,Nat.mul_mod_mul_left]
  rw[E]
  congr 1
  have hhD:P*K∣H:=by dsimp[H,P];rw[pow_succ'];exact ⟨b,by ring⟩
  have J:=congrArg (fun v:ℕ=>v%(P*K)) hE
  rw[show H*a=(P*K)*(b*a) by dsimp[H,P];rw[pow_succ'];ring,Nat.add_mul_mod_self_left] at J
  exact J

private theorem aligned_word_mem159 (b h K j r t:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K)
    (hj:j < K) (hr:r  <  b^h) (ht:t ∈ actualFiber157 b h K (b*(b^h*j+r))):
    prefixWord159 b (h-1) (b^(h+1)*K-h) (b*t) ∈ wordFiber157 b h r := by
  have ht':t  <  (b^(h+1)*K-h)/b:=Finset.mem_range.mp (Finset.mem_filter.mp ht).1
  have hY:rumorSeq b (b^(h+1)*K-h) (b*t) h=b*(b^h*j+r):=(Finset.mem_filter.mp ht).2
  obtain ⟨ha,_,_,hF⟩:=aligned_prefix159 b h K t hb hh hK ht'
  let a:=prefixWord159 b (h-1) (b^(h+1)*K-h) (b*t)
  change a  <  b^(h-1) at ha
  change rumorSeq b (b^(h+1)*K-h) (b*t) h=b*((b^h*t+wordCode b (h-1) a)%(b^h*K)) at hF
  rw[hY] at hF
  have E:=Nat.eq_of_mul_eq_mul_left (show 0  <  b by omega) hF
  have J:=congrArg (fun z:ℕ=>z%b^h) E
  rw[Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr,Nat.mod_mod_of_dvd _ (dvd_mul_right (b^h) K),Nat.mul_add_mod_self_left] at J
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha,J.symm⟩

private def fiberCoord159 (b h K t:ℕ):ℕ×ℕ:=
  ((t/K)%b,prefixWord159 b (h-1) (b^(h+1)*K-h) (b*t))

private theorem fiber_coord_mem159 (b h K j r t:ℕ)
    (hb:1 < b) (hh:0 < h) (hK:h≤K) (hj:j<K) (hr:r < b^h)
    (ht:t∈actualFiber157 b h K (b*(b^h*j+r))):
    fiberCoord159 b h K t∈(Finset.range b).product (wordFiber157 b h r) := by
  refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt (t/K) (by omega:0 < b)),?_⟩
  exact aligned_word_mem159 b h K j r t hb hh hK hj hr ht

private theorem fiber_coord_inj159 (b h K j r:ℕ)
    (hb:1 < b) (hh:0 < h) (hK:h≤K):
    Set.InjOn (fiberCoord159 b h K) (↑(actualFiber157 b h K (b*(b^h*j+r)))) := by
  classical
  let H:=b^(h+1)*K
  let P:=b^h
  let M:=H-h
  let A:=fun t=>prefixWord159 b (h-1) M (b*t)
  let f:=fun t:ℕ => ((t/K)%b,A t)
  have hK0:0 < K:=by omega
  have hP:0 < P:=pow_pos (by omega) _
  change Set.InjOn f (↑(actualFiber157 b h K (b*(P*j+r))))
  intro t ht u hu hEq
  have ht0:t ∈ actualFiber157 b h K (b*(P*j+r)):=ht
  have hu0:u ∈ actualFiber157 b h K (b*(P*j+r)):=hu
  have ht':t  <  M/b:=Finset.mem_range.mp (Finset.mem_filter.mp ht0).1
  have hu':u  <  M/b:=Finset.mem_range.mp (Finset.mem_filter.mp hu0).1
  have hYt:rumorSeq b M (b*t) h=b*(P*j+r):=(Finset.mem_filter.mp ht0).2
  have hYu:rumorSeq b M (b*u) h=b*(P*j+r):=(Finset.mem_filter.mp hu0).2
  obtain ⟨_,hzt,hEt,hFt⟩:=aligned_prefix159 b h K t hb hh hK ht'
  obtain ⟨_,hzu,hEu,hFu⟩:=aligned_prefix159 b h K u hb hh hK hu'
  change rumorSeq b M (b*t) (h-1) < H-1 at hzt
  change rumorSeq b M (b*u) (h-1) < H-1 at hzu
  change rumorSeq b M (b*t) (h-1)+H*(A t)=P*t+wordCode b (h-1) (A t) at hEt
  change rumorSeq b M (b*u) (h-1)+H*(A u)=P*u+wordCode b (h-1) (A u) at hEu
  change rumorSeq b M (b*t) h=b*((P*t+wordCode b (h-1) (A t))%(P*K)) at hFt
  change rumorSeq b M (b*u) h=b*((P*u+wordCode b (h-1) (A u))%(P*K)) at hFu
  have hA:A t=A u:=congrArg Prod.snd hEq
  have hD:(t/K)%b=(u/K)%b:=congrArg Prod.fst hEq
  rw[hA] at hEt hFt
  have hF: (P*t+wordCode b (h-1) (A u))%(P*K)=(P*u+wordCode b (h-1) (A u))%(P*K):=by
    apply Nat.eq_of_mul_eq_mul_left (show 0  <  b by omega)
    rw[←hFt,←hFu,hYt,hYu]
  have hRem:=remainder_eq159 P K t u (wordCode b (h-1) (A u)) hP hK0 hF
  have hRt:=Nat.mod_add_div t K
  have hRu:=Nat.mod_add_div u K
  have hQt:=Nat.mod_add_div (t/K) b
  have hQu:=Nat.mod_add_div (u/K) b
  rw[hRem] at hRt
  rw[hD] at hQt
  have Mt:=congrArg (fun z:ℕ=>K*z) hQt
  have Mu:=congrArg (fun z:ℕ=>K*z) hQu
  have hBalance:t+K*b*(u/K/b)=u+K*b*(t/K/b):=by
    nlinarith only[hRt,hRu,Mt,Mu]
  have hW:P*(b*K)=H:=by dsimp[P,H];rw[pow_succ];ring
  by_contra hn
  rcases lt_or_gt_of_ne hn with htu|hut
  · have hlt:t/K/b  <  u/K/b:=by
      by_contra hn
      have J:=Nat.mul_le_mul_left (K*b) (show u/K/b ≤ t/K/b by omega)
      omega
    have hDiff:t+b*K ≤ u:=by
      have J:=Nat.mul_le_mul_left (K*b) (show t/K/b+1 ≤ u/K/b by omega)
      nlinarith only[hBalance,J]
    have hMul:=Nat.mul_le_mul_left P hDiff
    have hzt':rumorSeq b M (b*t) (h-1) < H:=by omega
    have hzu':rumorSeq b M (b*u) (h-1) < H:=by omega
    nlinarith only[hEt,hEu,hzt',hzu',hMul,hW,Nat.zero_le (rumorSeq b M (b*t) (h-1)),Nat.zero_le (rumorSeq b M (b*u) (h-1))]
  · have hlt:u/K/b  <  t/K/b:=by
      by_contra hn
      have J:=Nat.mul_le_mul_left (K*b) (show t/K/b ≤ u/K/b by omega)
      omega
    have hDiff:u+b*K ≤ t:=by
      have J:=Nat.mul_le_mul_left (K*b) (show u/K/b+1 ≤ t/K/b by omega)
      nlinarith only[hBalance,J]
    have hMul:=Nat.mul_le_mul_left P hDiff
    have hzt':rumorSeq b M (b*t) (h-1) < H:=by omega
    have hzu':rumorSeq b M (b*u) (h-1) < H:=by omega
    nlinarith only[hEt,hEu,hzt',hzu',hMul,hW,Nat.zero_le (rumorSeq b M (b*t) (h-1)),Nat.zero_le (rumorSeq b M (b*u) (h-1))]
/-- The number of actual histories for any aligned target is no more
than b times its relaxed word count. The quotient-word assignment
is injective after storing only one extra digit. -/
theorem actual_multiplicity_upper159 (b h K j r:ℕ)
    (hb:1 < b) (hh:0 < h) (hK:h≤K) (hj:j<K) (hr:r < b^h):
    (actualFiber157 b h K (b*(b^h*j+r))).card ≤ b*(wordFiber157 b h r).card := by
  classical
  have C:=Finset.card_le_card_of_injOn (fiberCoord159 b h K)
    (fun t ht=>fiber_coord_mem159 b h K j r t hb hh hK hj hr ht)
    (fiber_coord_inj159 b h K j r hb hh hK)
  change (actualFiber157 b h K (b*(b^h*j+r))).card ≤ ((Finset.range b) ×ˢ wordFiber157 b h r).card at C
  rw[Finset.card_product,Finset.card_range] at C
  exact C

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- At sufficiently wide aligned layers, all quotient words are
realized simultaneously. Start in the leftmost (b−1)K-point part of each
fixed-modulus digit cylinder. The moving-modulus error remains bounded
by h*b^i−h and cannot cross a quotient boundary. -/
theorem coupled159 (b h K H:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K)
    (hH:H=b^(h+1)*K) (k:ℕ) (hk:0  <  k) (i a l e:ℕ)
    (hi:i+k=h) (ha:a  <  b^(k-1)) (hl:l  <  (b-1)*K) (he:e+h ≤ h*b^i):
    rumorSeq b (H-k) (b^(i+2)*K*a+b^(i+1)*l+e) k =
      (b^(h+1)*l+b^k*e+b*wordCode b (k-1) a)%H := by
  have hHbig:h  <  H:=by
    have hP:2 ≤ b^(h+1):=by
      have I:=Nat.pow_le_pow_right (by omega:0  <  b) (show 1 ≤ h+1 by omega)
      exact (show 2 ≤ b by omega).trans (by simpa only[pow_one] using I)
    have E:=Nat.mul_le_mul_right K hP
    rw[hH]
    omega
  induction k generalizing i a e with
  | zero=>omega
  | succ k ih=>
    by_cases hz:k=0
    · subst k
      have hA:a=0:=by simpa using ha
      subst a
      have hI:i+1=h:=by omega
      simp only[Nat.succ_eq_add_one,Nat.zero_add,rumorSeq,zero_mul,zero_add,pow_one,
        Nat.add_sub_cancel,wordCode,Nat.sub_self,mul_zero,add_zero] at *
      rw[show 1+(H-1)=H by omega,←hI,pow_succ b (i+1)]
      ring_nf
    have hk0:0  <  k:=by omega
    let P:=b^(k-1)
    let q:=a/P
    let a':=a%P
    let e':=b*e+q*k
    have hP:0  <  P:=pow_pos (by omega) _
    have hA':a'  <  P:=Nat.mod_lt _ hP
    have hA: a=P*q+a':=by
      have E:=Nat.mod_add_div a P
      dsimp[q,a'];omega
    have hq:q  <  b:=by
      apply (Nat.div_lt_iff_lt_mul hP).mpr
      change a < b*P
      rw[show b*P=b^k by dsimp[P];rw[←pow_succ',show k-1+1=k by omega]]
      simpa using ha
    have hI:i+1+k=h:=by omega
    have hQ: q*k ≤ (b-1)*h:=Nat.mul_le_mul (by omega) (by omega)
    have hE1:=Nat.mul_le_mul_left b he
    have hE2:e'+h ≤ h*b^(i+1):=by
      dsimp[e'];rw[pow_succ b i]
      have hB:b-1+1=b:=Nat.sub_add_cancel (by omega)
      have hB':=(congrArg (fun x:ℕ=>x*h) hB)
      nlinarith only[hE1,hQ,hB']
    have hHP:b^(i+3)*K*P=H:=by
      dsimp[P];rw[hH, mul_comm (b^(i+3)*K) (b^(k-1)),←mul_assoc,←pow_add]
      congr 2
      omega
    have hY1:=Nat.mul_le_mul_left (b^(i+3)*K) (show a'+1 ≤ P by omega)
    have hY2:b^(i+3)*K*(a'+1) ≤ H:=hY1.trans_eq hHP
    have hL1:=Nat.mul_lt_mul_of_pos_left hl (pow_pos (by omega:0  <  b) (i+2))
    have hErr:e'+k ≤ b^(i+2)*K:=by
      have J:=Nat.mul_le_mul_right (b^(i+1)) hK
      have L:b^(i+1)*K ≤ b^(i+2)*K:=by
        calc
          b^(i+1)*K ≤ b*(b^(i+1)*K):=by
            simpa only[one_mul] using Nat.mul_le_mul_right (b^(i+1)*K) (show 1 ≤ b by omega)
          _=b^(i+2)*K:=by
            rw[show i+2=i+1+1 by omega,pow_succ b (i+1)]
            ring
      have J':h*b^(i+1) ≤ b^(i+1)*K:=by simpa only[mul_comm K (b^(i+1))] using J
      exact (show e'+k ≤ h*b^(i+1) by omega).trans (J'.trans L)
    have h2:(b-1)*b^(i+2)*K+b^(i+2)*K = b^(i+3)*K:=by
      have E:b-1+1=b:=Nat.sub_add_cancel (by omega)
      calc
        (b-1)*b^(i+2)*K+b^(i+2)*K=(b-1+1)*b^(i+2)*K:=by ring
        _=b^(i+3)*K:=by rw[E,show i+3=i+2+1 by omega,pow_succ b (i+2)];ring
    have hBound:b^(i+3)*K*a'+b^(i+2)*l+e'  <  H-k:=by
      have J:b^(i+3)*K*a'+b^(i+2)*l+e'+k  <  H:=by nlinarith only[hY2,hL1,hErr,h2]
      omega
    have hStepEq:b*(b^(i+2)*K*a+b^(i+1)*l+e)=
        q*(H-k)+(b^(i+3)*K*a'+b^(i+2)*l+e'):=by
      have pow1:b^(i+2)=b^(i+1)*b:=by rw[show i+2=i+1+1 by omega,pow_succ]
      have pow2:b^(i+3)=b^(i+2)*b:=by rw[show i+3=i+2+1 by omega,pow_succ]
      have hStepBase:b*(b^(i+2)*K*a+b^(i+1)*l+e)=
          b^(i+3)*K*a+b^(i+2)*l+b*e:=by rw[pow2,pow1];ring
      have hSplit:b^(i+3)*K*a=b^(i+3)*K*a'+H*q:=by
        calc
          b^(i+3)*K*a=b^(i+3)*K*a'+(b^(i+3)*K*P)*q:=by rw[hA];ring
          _=_:=by rw[hHP]
      have hSub:H-k+k=H:=Nat.sub_add_cancel (by omega)
      have hSubQ:=congrArg (fun z:ℕ=>q*z) hSub
      rw[hStepBase,hSplit]
      dsimp[e']
      nlinarith only[hSubQ]
    have hStep:b*(b^(i+2)*K*a+b^(i+1)*l+e)%(H-(k+1)+1)=
        b^(i+3)*K*a'+b^(i+2)*l+e':=by
      rw[show H-(k+1)+1=H-k by omega,hStepEq,
        Nat.mul_comm q (H-k),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hBound]
    have hShift:=shifted_one157 b (H-(k+1)) (b^(i+2)*K*a+b^(i+1)*l+e) k
    rw[show H-(k+1)+1=H-k by omega] at hShift
    -- use the original version to rewrite the first-step residue
    have hShift':rumorSeq b (H-k) (b^(i+3)*K*a'+b^(i+2)*l+e') k=
        rumorSeq b (H-(k+1)) (b^(i+2)*K*a+b^(i+1)*l+e) (k+1):=by
      have E:=shifted_one157 b (H-(k+1)) (b^(i+2)*K*a+b^(i+1)*l+e) k
      rw[hStep,show H-(k+1)+1=H-k by omega,show 1+k=k+1 by omega] at E
      exact E
    have hCode:wordCode b ((k+1)-1) a=wordCode b (k-1) a'+q*k*b^(k-1):=by
      rw[show (k+1)-1=k by omega,show k=k-1+1 by omega,wordCode]
      dsimp[a',q,P]
    rw[←hShift']
    have hRec:=ih hk0 (i+1) a' e' hI hA' hE2
    -- i+1+2 and i+3 coincide by arithmetic
    rw[show i+1+2=i+3 by omega,show i+1+1=i+2 by omega] at hRec
    rw[hRec,hCode]
    congr 1
    dsimp[e']
    rw[pow_succ b k,show b^k=b^(k-1)*b by rw[←pow_succ,show k-1+1=k by omega]]
    ring

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- Each word has a canonical predecessor in a disjoint input interval,
for every lift of its residue. -/
theorem canonical_preimage159 (b h K a j r:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K)
    (ha:a  <  b^(h-1)) (hj:j  <  K) (v:ℕ) (hv:v  <  b-1) (hr:wordCode b (h-1) a%b^h=r):
    ∃ t ∈ actualFiber157 b h K (b*(b^h*j+r)),
      a*b*K+v*K ≤ t ∧ t  <  a*b*K+(v+1)*K := by
  let H:=b^(h+1)*K
  have hK0:0  <  K:=by omega
  have hP:0  <  b^h:=pow_pos (by omega) _
  have hHbig:h  <  H:=by
    have I:=Nat.pow_le_pow_right (by omega:0  <  b) (show 1 ≤ h+1 by omega)
    have J:2 ≤ b^(h+1):=(show 2 ≤ b by omega).trans (by simpa only[pow_one] using I)
    have E:=Nat.mul_le_mul_right K J
    dsimp[H];omega
  obtain ⟨l0,hl0,hL0⟩:=lift_residue157 (b^h) K (wordCode b (h-1) a) j hP hK0 hj
  let l:=l0+v*K
  have hl:l  <  (b-1)*K:=by
    have E:=Nat.mul_le_mul_right K (show v+1 ≤ b-1 by omega)
    dsimp[l];nlinarith only[E,hl0]
  have hL:(b^h*l+wordCode b (h-1) a)%(b^h*K)=b^h*j+wordCode b (h-1) a%b^h:=by
    dsimp[l]
    rw[show b^h*(l0+v*K)+wordCode b (h-1) a=
      (b^h*l0+wordCode b (h-1) a)+(b^h*K)*v by ring,Nat.add_mul_mod_self_left]
    exact hL0
  let t:=a*b*K+l
  have hA:=Nat.mul_le_mul_left (b^2*K) (show a+1 ≤ b^(h-1) by omega)
  have hPow:b^2*K*b^(h-1)=H:=by
    dsimp[H];rw[mul_right_comm,←pow_add,show 2+(h-1)=h+1 by omega]
  have hA':b^2*K*(a+1) ≤ H:=hA.trans_eq hPow
  have hL2:b*(b-1)*K+K ≤ b^2*K:=by
    have H:b-1+1=b:=Nat.sub_add_cancel (by omega)
    have I:K ≤ b*K:=by simpa only[one_mul] using Nat.mul_le_mul_right K (show 1 ≤ b by omega)
    nlinarith only[I,congrArg (fun z:ℕ=>b*z*K) H]
  have hMargin:b*t+h+b ≤ H:=by
    have E:=Nat.mul_le_mul_left b (show l+1 ≤ (b-1)*K by omega)
    dsimp[t]
    nlinarith only[hA',hL2,E,hK]
  have ht:t  <  (H-h) / b:=by
    have J:b*(t+1) ≤ H-h:=by
      have E:H-h+h=H:=Nat.sub_add_cancel (by omega)
      nlinarith only[E,hMargin]
    have I:t+1 ≤ (H-h) / b:=(Nat.le_div_iff_mul_le (by omega:0  <  b)).mpr (by nlinarith only[J])
    omega
  have hC:=coupled159 b h K H hb hh hK rfl h hh 0 a l 0 (by omega) ha hl (by simp)
  simp only[zero_add,mul_zero,add_zero,pow_one] at hC
  have hCodeEq:(b^(h+1)*l+b*wordCode b (h-1) a)%H=b*(b^h*j+r):=by
    dsimp[H]
    rw[show b^(h+1)=b*b^h by rw[pow_succ']]
    rw[show b*b^h*l+b*wordCode b (h-1) a=b*(b^h*l+wordCode b (h-1) a) by ring,
      show b*b^h*K=b*(b^h*K) by ring,Nat.mul_mod_mul_left,hL,hr]
  rw[hCodeEq] at hC
  refine ⟨t,?_,by dsimp[t,l];omega,by dsimp[t,l];nlinarith only[hl0]⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr ht,?_⟩
  dsimp[t,H] at *
  convert hC using 1  <;> ring

/-- The extra K-point pieces of the canonical quotient cylinders
provide (b−1) distinct actual histories per relaxed word. -/
theorem actual_multiplicity_lower159 (b h K j r:ℕ)
    (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K) (hj:j  <  K):
    (b-1)*(wordFiber157 b h r).card ≤ (actualFiber157 b h K (b*(b^h*j+r))).card := by
  classical
  let S:Finset (ℕ×ℕ):=(Finset.range (b-1)).product (wordFiber157 b h r)
  have P (z:ℕ×ℕ)(hz:z ∈ S):
      ∃ t ∈ actualFiber157 b h K (b*(b^h*j+r)),
        z.2*b*K+z.1*K ≤ t ∧ t  <  z.2*b*K+(z.1+1)*K := by
    obtain ⟨hv,ha⟩:=Finset.mem_product.mp hz
    exact canonical_preimage159 b h K z.2 j r hb hh hK
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1) hj z.1 (Finset.mem_range.mp hv)
      (Finset.mem_filter.mp ha).2
  choose! f hf hL hU using P
  have hK0:0  <  K:=by omega
  have hInj:Set.InjOn f (↑S):=by
    intro a ha u hu hEq
    change a ∈ S at ha
    change u ∈ S at hu
    have hVa:a.1  <  b-1:=Finset.mem_range.mp (Finset.mem_product.mp ha).1
    have hVu:u.1  <  b-1:=Finset.mem_range.mp (Finset.mem_product.mp hu).1
    have Ea:a.2*b*K+a.1*K=(a.2*b+a.1)*K:=by ring
    have Eu:u.2*b*K+u.1*K=(u.2*b+u.1)*K:=by ring
    have Fa:a.2*b*K+(a.1+1)*K=(a.2*b+a.1+1)*K:=by ring
    have Fu:u.2*b*K+(u.1+1)*K=(u.2*b+u.1+1)*K:=by ring
    have hA:=hL a ha;have hB:=hL u hu
    have hC:=hU a ha;have hD:=hU u hu
    rw[Ea] at hA;rw[Eu] at hB;rw[Fa] at hC;rw[Fu] at hD
    have hZ:a.2*b+a.1=u.2*b+u.1:=by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h|h
      · have J:=Nat.mul_le_mul_right K (show a.2*b+a.1+1 ≤ u.2*b+u.1 by omega)
        omega
      · have J:=Nat.mul_le_mul_right K (show u.2*b+u.1+1 ≤ a.2*b+a.1 by omega)
        omega
    have h1:=congrArg (fun z:ℕ=>z%b) hZ
    rw[Nat.mul_comm a.2 b,Nat.mul_comm u.2 b,Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (by omega:a.1  <  b),Nat.mod_eq_of_lt (by omega:u.1  <  b)] at h1
    have h2:a.2=u.2:=Nat.eq_of_mul_eq_mul_right (by omega:0  <  b) (by omega)
    exact Prod.ext h1 h2
  have C:=Finset.card_le_card_of_injOn f hf hInj
  change ((Finset.range (b-1)) ×ˢ wordFiber157 b h r).card ≤ (actualFiber157 b h K (b*(b^h*j+r))).card at C
  rw[Finset.card_product,Finset.card_range] at C
  exact C

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- The expected full capacity of one grid point under the relaxed
word model. The exact deficit below measures the effect of the finite
boundary of the earlier moving-modulus layer. -/
private def fullCapacity159 (b h y:ℕ):ℕ:=b*(wordFiber157 b h ((y/b)%b^h)).card
private def gridDeficit159 (b h K y:ℕ):ℕ:=fullCapacity159 b h y-(actualFiber157 b h K y).card

private theorem word_fiber_sum159 (b h:ℕ):
    ∑ r ∈ wordResidues b h,(wordFiber157 b h r).card=b^(h-1) := by
  let S:=Finset.range (b^(h-1))
  let f:=fun a:ℕ=>wordCode b (h-1) a%b^h
  have E:=Finset.card_eq_sum_card_image f S
  simpa only[S,f,wordResidues,wordFiber157,Finset.card_range] using E.symm

private theorem full_capacity_sum159 (b h K:ℕ) (hb:0  <  b) (hh:0  <  h):
    ∑ y ∈ terminalGrid b h K,fullCapacity159 b h y=b^h*K := by
  let S:Finset (ℕ×ℕ):=(Finset.range K).product (wordResidues b h)
  let f:=fun z:ℕ×ℕ=>b*(b^h*z.1+z.2)
  have hInj:Set.InjOn f (↑S):=by
    intro z hz w hw hEq
    have E:b^h*z.1+z.2=b^h*w.1+w.2:=Nat.eq_of_mul_eq_mul_left hb hEq
    have hz2:=residue_bound157 b h z.2 hb (Finset.mem_product.mp hz).2
    have hw2:=residue_bound157 b h w.2 hb (Finset.mem_product.mp hw).2
    have h2:=congrArg (fun x:ℕ=>x%b^h) E
    rw[Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hz2,Nat.mod_eq_of_lt hw2] at h2
    have h1:z.1=w.1:=Nat.eq_of_mul_eq_mul_left (pow_pos hb h) (by omega)
    exact Prod.ext h1 h2
  change ∑ y ∈ S.image f,fullCapacity159 b h y=b^h*K
  rw[Finset.sum_image hInj]
  have hFun:∀ z ∈ S,fullCapacity159 b h (f z)=b*(wordFiber157 b h z.2).card:=by
    intro z hz
    have hr:=residue_bound157 b h z.2 hb (Finset.mem_product.mp hz).2
    dsimp[fullCapacity159,f]
    rw[Nat.mul_div_cancel_left _ hb,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr]
  rw[Finset.sum_congr rfl hFun]
  dsimp[S]
  rw[Finset.sum_product]
  simp only[←Finset.mul_sum,word_fiber_sum159,Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul]
  rw[show b^h=b^(h-1)*b by rw[←pow_succ,show h-1+1=h by omega]]
  ring

private theorem actual_capacity_sum159 (b h K:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K):
    ∑ y ∈ terminalGrid b h K,(actualFiber157 b h K y).card=(b^(h+1)*K-h)/b := by
  let H:=b^(h+1)*K
  let S:=Finset.range ((H-h)/b)
  let f:=fun t:ℕ=>rumorSeq b (H-h) (b*t) h
  have E:=Finset.card_eq_sum_card_image f S
  have E':(H-h)/b=∑ y ∈ S.image f,(actualFiber157 b h K y).card:=by
    simpa only[S,f,actualFiber157,H,Finset.card_range] using E
  have Q:S.image f=terminalGrid b h K:=actual_grid157 b h K hb hh hK
  rw[Q] at E'
  exact E'.symm

private theorem actual_le_full159 (b h K y:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K)
    (hy:y ∈ terminalGrid b h K):
    (actualFiber157 b h K y).card ≤ fullCapacity159 b h y := by
  obtain ⟨⟨j,r⟩,hj,rfl⟩:=Finset.mem_image.mp hy
  have hj':j < K:=Finset.mem_range.mp (Finset.mem_product.mp hj).1
  have hr:=residue_bound157 b h r (by omega:0  <  b) (Finset.mem_product.mp hj).2
  dsimp[fullCapacity159]
  rw[Nat.mul_div_cancel_left _ (by omega:0  <  b),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr]
  exact actual_multiplicity_upper159 b h K j r hb hh hK hj' hr

private theorem omitted_count159 (b h K:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K):
    b^h*K-(b^(h+1)*K-h)/b=(h+b-1)/b := by
  let P:=b^h*K
  let H:=b^(h+1)*K
  let q:=(H-h)/b
  let r:=(H-h)%b
  have hH:b*P=H:=by dsimp[H,P];rw[pow_succ'];ring
  have hBig:h ≤ H:=by
    have E:=Nat.mul_le_mul_right K (show 1 ≤ b^(h+1) from Nat.one_le_of_lt (pow_pos (show 0 < b by omega) _))
    dsimp[H];omega
  have hQ:q ≤ P:=by
    have J:q  <  P+1:=by
      apply (Nat.div_lt_iff_lt_mul (by omega:0  <  b)).mpr
      rw[←hH];nlinarith only[hBig,hb,show b*P-h≤b*P by omega]
    omega
  have hR:r  <  b:=Nat.mod_lt _ (by omega)
  have hEq:r+b*q=H-h:=Nat.mod_add_div _ _
  have D:b*(P-q)=h+r:=by
    have X:=congrArg (fun z:ℕ=>b*z) (Nat.sub_add_cancel hQ)
    have Y:H-h+h=H:=Nat.sub_add_cancel hBig
    nlinarith only[X,Y,hH,hEq]
  have hL:P-q ≤ (h+b-1)/b:=by
    apply (Nat.le_div_iff_mul_le (by omega:0  <  b)).mpr
    rw[mul_comm (P-q) b,D]
    omega
  have hU:(h+b-1)/b  <  P-q+1:=by
    apply (Nat.div_lt_iff_lt_mul (by omega:0  <  b)).mpr
    nlinarith only[D,show h+b-1  <  h+b by omega]
  change P-q=(h+b-1)/b
  omega

/-- Across the whole exact aligned image, the total shortfall from
b histories per relaxed word is only ceil(h/b), regardless of K.
This counts the missing starting states exactly, not asymptotically. -/
theorem total_deficit159 (b h K:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K):
    ∑ y ∈ terminalGrid b h K,gridDeficit159 b h K y=(h+b-1)/b := by
  unfold gridDeficit159
  rw[Finset.sum_tsub_distrib _ (fun y hy=>actual_le_full159 b h K y hb hh hK hy),
    full_capacity_sum159 b h K (by omega) hh,actual_capacity_sum159 b h K hb hh hK,
    omitted_count159 b h K hb hh hK]

/-- At most ceil(h/b) aligned target states can have less than full
multiplicity. The bound is independent of the number of grid lifts K. -/
theorem exceptional_targets159 (b h K:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K):
    ((terminalGrid b h K).filter (fun y=>0  <  gridDeficit159 b h K y)).card ≤ (h+b-1)/b := by
  let S:=terminalGrid b h K
  let T:=S.filter (fun y=>0  <  gridDeficit159 b h K y)
  have hL:T.card ≤ ∑ y ∈ T,gridDeficit159 b h K y:=by
    calc
      T.card=∑ _y ∈ T,(1:ℕ):=by simp
      _ ≤ _:=Finset.sum_le_sum (fun y hy=>Nat.one_le_of_lt (Finset.mem_filter.mp hy).2)
  have hU:∑ y ∈ T,gridDeficit159 b h K y ≤ ∑ y ∈ S,gridDeficit159 b h K y:=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
  exact hL.trans (hU.trans_eq (total_deficit159 b h K hb hh hK))

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- The selected digit slice takes one of the b K-point intervals in
each input cylinder. Every full-capacity endpoint is reached by every
slice, so each slice misses at most ceil(h/b) grid points. -/
private def digitSlice159 (b h K v:ℕ):Finset ℕ:=
  (Finset.range ((b^(h+1)*K-h)/b)).filter (fun t=>(t/K)%b=v)

private def sliceImage159 (b h K v:ℕ):Finset ℕ:=
  (digitSlice159 b h K v).image (fun t=>rumorSeq b (b^(h+1)*K-h) (b*t) h)

private def sliceMissing159 (b h K v:ℕ):Finset ℕ:=
  (terminalGrid b h K).filter (fun y=>y∉sliceImage159 b h K v)

private theorem word_nonempty159 (b h r:ℕ) (hr:r∈wordResidues b h):
    0 < (wordFiber157 b h r).card := by
  obtain ⟨a,ha,hA⟩:=Finset.mem_image.mp hr
  exact Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hA⟩⟩

private theorem grid_capacity_formula159 (b h K j r:ℕ) (hb:0 < b) (hr:r < b^h):
    fullCapacity159 b h (b*(b^h*j+r))=b*(wordFiber157 b h r).card := by
  dsimp[fullCapacity159]
  rw[Nat.mul_div_cancel_left _ hb,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr]

/-- Equality in the upper bound makes the injective word-digit
assignment surjective. No choice of extra digit can then be absent. -/
theorem saturated_slice159 (b h K v y:ℕ) (hb:1 < b) (hh:0 < h) (hK:h≤K)
    (hv:v < b) (hy:y∈terminalGrid b h K) (hd:gridDeficit159 b h K y=0):
    y∈sliceImage159 b h K v := by
  classical
  obtain ⟨⟨j,r⟩,hj,rfl⟩:=Finset.mem_image.mp hy
  have hj':j < K:=Finset.mem_range.mp (Finset.mem_product.mp hj).1
  have hrMem:r∈wordResidues b h:=(Finset.mem_product.mp hj).2
  have hr:=residue_bound157 b h r (by omega:0 < b) hrMem
  have hC:=word_nonempty159 b h r hrMem
  have hFull:(actualFiber157 b h K (b*(b^h*j+r))).card=b*(wordFiber157 b h r).card:=by
    have E:=actual_multiplicity_upper159 b h K j r hb hh hK hj' hr
    change gridDeficit159 b h K (b*(b^h*j+r))=0 at hd
    unfold gridDeficit159 at hd
    rw[grid_capacity_formula159 b h K j r (by omega) hr] at hd
    omega
  by_contra hn
  let S:=actualFiber157 b h K (b*(b^h*j+r))
  let T:=((Finset.range b).erase v).product (wordFiber157 b h r)
  have hMap (t:ℕ)(ht:t∈S):fiberCoord159 b h K t∈T:=by
    have E:=fiber_coord_mem159 b h K j r t hb hh hK hj' hr ht
    obtain ⟨h0,h1⟩:=Finset.mem_product.mp E
    have hne:(fiberCoord159 b h K t).1≠v:=by
      intro hEq
      apply hn
      have H1: t∈digitSlice159 b h K v:=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,hEq⟩
      exact Finset.mem_image.mpr ⟨t,H1,(Finset.mem_filter.mp ht).2⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hne,h0⟩,h1⟩
  have L:=Finset.card_le_card_of_injOn (fiberCoord159 b h K) hMap
    (fiber_coord_inj159 b h K j r hb hh hK)
  change S.card≤(((Finset.range b).erase v) ×ˢ wordFiber157 b h r).card at L
  rw[Finset.card_product,Finset.card_erase_of_mem (Finset.mem_range.mpr hv),Finset.card_range] at L
  change (actualFiber157 b h K (b*(b^h*j+r))).card≤_ at L
  rw[hFull] at L
  have E:b-1+1=b:=Nat.sub_add_cancel (by omega)
  nlinarith only[L,hC,congrArg (fun z:ℕ=>z*(wordFiber157 b h r).card) E]

/-- A fixed input digit slice misses only deficient grid targets. -/
theorem slice_missing_card159 (b h K v:ℕ) (hb:1 < b) (hh:0 < h) (hK:h≤K) (hv:v < b):
    (sliceMissing159 b h K v).card≤(h+b-1)/b := by
  have E:sliceMissing159 b h K v⊆(terminalGrid b h K).filter (fun y=>0 < gridDeficit159 b h K y):=by
    intro y hy
    obtain ⟨hy,hm⟩:=Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hy,?_⟩
    by_contra hn
    have hd:gridDeficit159 b h K y=0:=by omega
    exact hm (saturated_slice159 b h K v y hb hh hK hv hy hd)
  exact (Finset.card_le_card E).trans (exceptional_targets159 b h K hb hh hK)

/-- The first b−1 slices each cover the entire grid. This strengthens
the uniform lower multiplicity result to independently selectable
input cohorts, including when the upper bound is not saturated. -/
theorem early_slice_exact159 (b h K v:ℕ) (hb:1 < b) (hh:0 < h) (hK:h≤K) (hv:v < b-1):
    sliceImage159 b h K v=terminalGrid b h K := by
  classical
  have hK0:0 < K:=by omega
  apply Finset.Subset.antisymm
  · unfold sliceImage159
    have E:=Finset.image_subset_image (f:=fun t=>rumorSeq b (b^(h+1)*K-h) (b*t) h)
      (Finset.filter_subset (fun t=>(t/K)%b=v) (Finset.range ((b^(h+1)*K-h)/b)))
    rw[actual_grid157 b h K hb hh hK] at E
    exact E
  · intro y hy
    obtain ⟨⟨j,r⟩,hj,rfl⟩:=Finset.mem_image.mp hy
    have hj':j < K:=Finset.mem_range.mp (Finset.mem_product.mp hj).1
    obtain ⟨a,ha,hA⟩:=Finset.mem_image.mp (Finset.mem_product.mp hj).2
    obtain ⟨t,ht,hL,hU⟩:=canonical_preimage159 b h K a j r hb hh hK
      (Finset.mem_range.mp ha) hj' v hv hA
    have hD:t/K=a*b+v:=by
      have L:a*b+v≤t/K:=(Nat.le_div_iff_mul_le hK0).mpr (by nlinarith only[hL])
      have U:t/K < a*b+v+1:=(Nat.div_lt_iff_lt_mul hK0).mpr (by nlinarith only[hU])
      omega
    have hV:t/K%b=v:=by rw[hD,mul_comm a b,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega:v < b)]
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,hV⟩,(Finset.mem_filter.mp ht).2⟩

/-- If a selected earlier slice terminates, only its missing positive
grid states need an additional argument. There are at most ceil(h/b)
such states, and for the first b−1 slices none at all. -/
theorem slice_terminate159 (b h K v:ℕ) (hb:1 < b) (hh:0 < h) (hK:h≤K)
    (hv:v < b) (hSlice:∀ t∈digitSlice159 b h K v,∃ k,rumorSeq b (b^(h+1)*K-h) (b*t) k=0)
    (hMissing:∀ y∈sliceMissing159 b h K v,0 < y→∃ k,rumorSeq b (b^(h+1)*K) y k=0):
    ∀ y∈positiveGrid157 b h K,∃ k,rumorSeq b (b^(h+1)*K) y k=0 := by
  intro y hy
  obtain ⟨hY,hyG⟩:=Finset.mem_erase.mp hy
  by_cases hI:y∈sliceImage159 b h K v
  · obtain ⟨t,ht,hT⟩:=Finset.mem_image.mp hI
    obtain ⟨k,hk⟩:=hSlice t ht
    have hM:(b^(h+1)*K-h)+h=b^(h+1)*K:=by
      apply Nat.sub_add_cancel
      have E:=Nat.mul_le_mul_right K (show 1≤b^(h+1) from Nat.one_le_of_lt (pow_pos (show 0<b by omega) _))
      omega
    have J:h≤k:=by
      by_contra hn
      have E:=shifted155 b (b^(h+1)*K-h) (b*t) k (h-k)
      rw[show k+(h-k)=h by omega,hk,PrimeBlock153.zero_state,hT] at E
      exact hY E.symm
    have E:=shifted155 b (b^(h+1)*K-h) (b*t) h (k-h)
    rw[hM,hT,show h+(k-h)=k by omega,hk] at E
    exact ⟨k-h,E⟩
  · exact hMissing y (Finset.mem_filter.mpr ⟨hyG,hI⟩) (by omega)

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- The weighted digit code also peels its least significant digit.
This form enables a reverse construction with an exact affine lift. -/
private theorem low_code159 (b k a:ℕ) (hb:1 < b) (ha:a < b^(k+1)):
    wordCode b (k+1) a=a%b+b*(wordCode b k (a/b)+a/b) := by
  induction k generalizing a with
  |zero=>
    have h:a < b:=by simpa using ha
    simp[wordCode,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]
  |succ k ih=>
    let P:=b^(k+1)
    let q:=a/P
    let c:=a%P
    have hP:0 < P:=pow_pos (by omega) _
    have hc:c < P:=Nat.mod_lt _ hP
    have hA:a=q*P+c:=by
      have E:=Nat.mod_add_div a P
      dsimp[q,c];nlinarith only[E]
    have hD:b∣P:=by dsimp[P];rw[pow_succ'];exact dvd_mul_right b (b^k)
    have hRem:a%b=c%b:=by
      rw[hA,show q*P=b*(q*b^k) by dsimp[P];rw[pow_succ'];ring,Nat.mul_add_mod_self_left]
    have hDiv:a/b=q*b^k+c/b:=by
      rw[hA,show q*P=b*(q*b^k) by dsimp[P];rw[pow_succ'];ring,Nat.mul_add_div (by omega:0 < b)]
    have hCdiv:c/b < b^k:=by
      apply (Nat.div_lt_iff_lt_mul (by omega:0 < b)).mpr
      dsimp[P] at hc;rw[←pow_succ];exact hc
    have hCode:=res_add_digit b (k+1) q c (by omega) hc
    have hCode':=res_add_digit b k q (c/b) (by omega) hCdiv
    rw[←hA] at hCode
    rw[hCode,hRem,hDiv,hCode',ih c hc]
    rw[pow_succ b k]
    ring

private theorem word_code_bound159 (b k a:ℕ) (hb:0 < b):wordCode b k a≤k*a := by
  induction k generalizing a with
  |zero=>simp[wordCode]
  |succ k ih=>
    let P:=b^k
    have E:=Nat.mod_add_div a P
    have I:=ih (a%P)
    have J:=Nat.mul_le_mul_right (a%P) (show k≤k+1 by omega)
    rw[wordCode]
    change wordCode b k (a%P)+(a/P)*(k+1)*P≤(k+1)*a
    have F:=congrArg (fun z:ℕ=>z*(k+1)) E
    nlinarith only[I,J,F]

/-- An exact affine prefix lift with sufficient terminal margin is a
valid moving-modulus trajectory, not merely a relaxed congruence.
The reverse error bound is b^(k+1)-1 after k remaining steps. -/
theorem inverse_margin159 (b M x k a z:ℕ) (hb:1 < b) (ha:a < b^k)
    (hz:z+(b^(k+1)-1)≤M+k)
    (hE:z+(M+k+1)*a=b^k*x+wordCode b k a):
    rumorSeq b M x k=z ∧ x < M := by
  induction k generalizing a z with
  |zero=>
    have hA:a=0:=by simpa using ha
    subst a
    simp only[rumorSeq,wordCode,pow_zero,one_mul,mul_zero,add_zero] at hE ⊢
    simp only[zero_add,pow_one] at hz
    exact ⟨hE.symm,by omega⟩
  |succ k ih=>
    let L:=M+k+1
    let d:=a%b
    let c:=a/b
    let u:=(z+L*d)/b
    have hd:d < b:=Nat.mod_lt _ (by omega)
    have hc:c < b^k:=by
      apply (Nat.div_lt_iff_lt_mul (by omega:0 < b)).mpr
      rw[←pow_succ];exact ha
    have hA:d+b*c=a:=Nat.mod_add_div _ _
    have hCode:=low_code159 b k a hb ha
    change wordCode b (k+1) a=d+b*(wordCode b k c+c) at hCode
    have hEq:z+L*d+b*L*c=b*(b^k*x+wordCode b k c):=by
      rw[hCode,pow_succ] at hE
      have E:=congrArg (fun v:ℕ=>(L+1)*v) hA
      change z+(L+1)*a=b^k*b*x+(d+b*(wordCode b k c+c)) at hE
      nlinarith only[hE,E]
    have hMod:(z+L*d)%b=0:=by
      have E:=congrArg (fun v:ℕ=>v%b) hEq
      rw[show b*L*c=b*(L*c) by ring,Nat.add_mul_mod_self_left,Nat.mul_mod_right] at E
      exact E
    have hU:b*u=z+L*d:=by
      have E:=Nat.mod_add_div (z+L*d) b
      rw[hMod,zero_add] at E
      exact E
    have hLift:u+(M+k+1)*c=b^k*x+wordCode b k c:=by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < b by omega)
      change b*(u+L*c)=b*(b^k*x+wordCode b k c)
      rw[mul_add,hU]
      nlinarith only[hEq]
    have hB:0 < b^(k+1):=pow_pos (by omega) _
    have hZ:z+b^(k+1)*b≤L+1:=by
      have J:0 < b^(k+1+1):=pow_pos (by omega) _
      have E:b^(k+1+1)-1+1=b^(k+1+1):=Nat.sub_add_cancel (by omega)
      change z+(b^(k+1+1)-1)≤L at hz
      rw[pow_succ b (k+1)] at E hz
      omega
    have hD: L*d+L≤L*b:=by
      have E:=Nat.mul_le_mul_left L (show d+1≤b by omega)
      nlinarith only[E]
    have hU2:u+b^(k+1)≤L:=by
      by_contra hn
      have E:=Nat.mul_le_mul_left b (show L+1≤u+b^(k+1) by omega)
      nlinarith only[E,hU,hZ,hD,hb]
    have hMargin:u+(b^(k+1)-1)≤M+k:=by dsimp[L] at hU2;omega
    obtain ⟨hTraj,hX⟩:=ih c u hc hMargin hLift
    have hzL:z < L:=by
      have J:2≤b^(k+1+1):=by
        have E:=Nat.pow_le_pow_right (by omega:0 < b) (show 1≤k+1+1 by omega)
        exact (show 2≤b by omega).trans (by simpa only[pow_one] using E)
      change z+(b^(k+1+1)-1)≤L at hz
      omega
    refine ⟨?_,hX⟩
    rw[rumorSeq,hTraj]
    rw[show k+1+M=L by dsimp[L];omega]
    rw[hU,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hzL]

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- At a genuinely aligned layer b|h, every word and every prefix
lift has an actual predecessor for every target lift except the last.
The large terminal margin is maintained by exact reverse division. -/
theorem interior_preimage159 (b h K a j r w:ℕ)
    (hb:1 < b) (hh:0 < h) (hK:h≤K) (hd:b∣h)
    (ha:a < b^(h-1)) (hj:j+1 < K) (hr:wordCode b (h-1) a%b^h=r) (hw:w < b):
    let H:=b^(h+1)*K
    let P:=b^h
    let z:=P*(w*K+j)+r
    ∃ t∈actualFiber157 b h K (b*(P*j+r)),
      rumorSeq b (H-h) (b*t) (h-1)=z ∧
      z+H*a=P*t+wordCode b (h-1) a := by
  let H:=b^(h+1)*K
  let P:=b^h
  let D:=wordCode b (h-1) a
  let c:=D/P
  let z:=P*(w*K+j)+r
  let t:=a*b*K+w*K+j-c
  have hP:0 < P:=pow_pos (by omega) _
  have hK0:0 < K:=by omega
  have hH:b*P*K=H:=by dsimp[H,P];rw[pow_succ']
  have hD:D≤(h-1)*a:=word_code_bound159 b (h-1) a (by omega)
  have hC:c≤a*b*K:=by
    have E:=Nat.div_le_self D P
    have J:=Nat.mul_le_mul_right a (show h-1≤K by omega)
    have I:K≤b*K:=by simpa only[one_mul] using Nat.mul_le_mul_right K (show 1≤b by omega)
    have V:=Nat.mul_le_mul_right a I
    dsimp[c];nlinarith only[E,hD,J,V]
  have hT:t+c=a*b*K+w*K+j:=Nat.sub_add_cancel (by omega)
  have hCD:r+P*c=D:=by
    have E:=Nat.mod_add_div D P
    change D%P=r at hr
    rw[hr] at E;exact E
  have hR:r < P:=by rw[←hr];exact Nat.mod_lt _ hP
  have hEq:z+H*a=P*t+D:=by
    dsimp[z]
    have E:=congrArg (fun z:ℕ=>P*z) hT
    nlinarith only[E,hCD,hH]
  have hBig:h < H:=by
    have I:=Nat.pow_le_pow_right (by omega:0 < b) (show 1≤h+1 by omega)
    have J:2≤b^(h+1):=(show 2≤b by omega).trans (by simpa only[pow_one] using I)
    have E:=Nat.mul_le_mul_right K J
    dsimp[H];omega
  have hM:H-h+(h-1)=H-1:=by omega
  have hMargin:z+(P-1)≤H-1:=by
    have J:=Nat.mul_le_mul_right K (show w+1≤b by omega)
    have L:w*K+j+2≤b*K:=by nlinarith only[J,hj]
    have E:=Nat.mul_le_mul_left P L
    have F:P*(b*K)=H:=by nlinarith only[hH]
    dsimp[z]
    have G:P-1+1=P:=Nat.sub_add_cancel (by omega)
    have Q:H-1+1=H:=Nat.sub_add_cancel (by omega)
    nlinarith only[E,F,G,Q,hR]
  have hEq':z+(H-h+(h-1)+1)*a=b^(h-1)*(b*t)+wordCode b (h-1) a:=by
    rw[hM,show H-1+1=H by omega,show b^(h-1)*(b*t)=P*t by
      dsimp[P];rw[show b^h=b^(h-1)*b by rw[←pow_succ,show h-1+1=h by omega]];ring]
    exact hEq
  have hMargin':z+(b^((h-1)+1)-1)≤H-h+(h-1):=by
    rw[show h-1+1=h by omega,hM];exact hMargin
  obtain ⟨hTraj,hX⟩:=inverse_margin159 b (H-h) (b*t) (h-1) a z hb ha hMargin' hEq'
  have hDiv:b∣H-h:=by
    apply Nat.dvd_sub _ hd
    exact ⟨P*K,by rw[←hH];ring⟩
  have ht:t < (H-h)/b:=by
    have E:b*((H-h)/b)=H-h:=Nat.mul_div_cancel' hDiv
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    rw[E];exact hX
  have hLast:rumorSeq b (H-h) (b*t) h=b*z%H:=by
    have E:rumorSeq b (H-h) (b*t) (h-1+1)=b*z%H:=by
      rw[rumorSeq,hTraj];congr 1;omega
    simpa only[show h-1+1=h by omega] using E
  have hTarget:b*z%H=b*(P*j+r):=by
    dsimp[z]
    rw[←hH,show b*P*K=b*(P*K) by ring,Nat.mul_mod_mul_left]
    congr 1
    rw[show P*(w*K+j)+r=(P*j+r)+(P*K)*w by ring,Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have J:=Nat.mul_le_mul_right P (show j+1≤K by omega)
    nlinarith only[J,hR]
  refine ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,hLast.trans hTarget⟩,hTraj,hEq⟩

/-- No capacity is lost in the first K−1 lifts of an aligned grid.
In particular all deficits can be localized to the single highest
copy of the weighted residue set, not just counted globally. -/
theorem interior_saturated159 (b h K j r:ℕ) (hb:1 < b) (hh:0 < h) (hK:h≤K)
    (hd:b∣h) (hj:j+1 < K) (hr:r < b^h):
    (actualFiber157 b h K (b*(b^h*j+r))).card=b*(wordFiber157 b h r).card := by
  classical
  let H:=b^(h+1)*K
  let P:=b^h
  let S:Finset (ℕ×ℕ):=(Finset.range b).product (wordFiber157 b h r)
  have hP:0 < P:=pow_pos (by omega) _
  have hD (a:ℕ)(ha:a < b^(h-1)):wordCode b (h-1) a < H:=by
    have E:=word_code_bound159 b (h-1) a (by omega)
    have J:=Nat.mul_le_mul_right a (show h-1≤K by omega)
    have Ka:=Nat.mul_lt_mul_of_pos_left ha (by omega:0 < K)
    have Pow:b^(h-1)≤b^(h+1):=Nat.pow_le_pow_right (by omega) (by omega)
    have L:=Nat.mul_le_mul_left K Pow
    dsimp[H];nlinarith only[E,J,Ka,L]
  have hPre (z:ℕ×ℕ)(hz:z∈S):
      ∃ t∈actualFiber157 b h K (b*(P*j+r)),
        rumorSeq b (H-h) (b*t) (h-1)=P*(z.1*K+j)+r ∧
        P*(z.1*K+j)+r+H*z.2=P*t+wordCode b (h-1) z.2 := by
    obtain ⟨hw,ha⟩:=Finset.mem_product.mp hz
    exact interior_preimage159 b h K z.2 j r z.1 hb hh hK hd
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1) hj (Finset.mem_filter.mp ha).2 (Finset.mem_range.mp hw)
  choose! f hf hZ hE using hPre
  have hInj:Set.InjOn f (↑S):=by
    intro z hz u hu hEq
    have Z:=hZ z hz
    have U:=hZ u hu
    rw[hEq] at Z
    have hW:z.1=u.1:=by
      have E:P*(z.1*K+j)=P*(u.1*K+j):=by omega
      have L:=Nat.eq_of_mul_eq_mul_left hP E
      exact Nat.eq_of_mul_eq_mul_right (by omega:0 < K) (by omega)
    have E:=hE z hz;have F:=hE u hu
    rw[hEq,hW] at E
    have hDz:=hD z.2 (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hz).2).1)
    have hDu:=hD u.2 (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hu).2).1)
    have hA:z.2=u.2:=by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hlt|hlt
      · have J:=Nat.mul_le_mul_left H (show z.2+1≤u.2 by omega)
        nlinarith only[E,F,J,hDu,Nat.zero_le (wordCode b (h-1) z.2)]
      · have J:=Nat.mul_le_mul_left H (show u.2+1≤z.2 by omega)
        nlinarith only[E,F,J,hDz,Nat.zero_le (wordCode b (h-1) u.2)]
    exact Prod.ext hW hA
  have C:=Finset.card_le_card_of_injOn f hf hInj
  change ((Finset.range b) ×ˢ wordFiber157 b h r).card≤(actualFiber157 b h K (b*(P*j+r))).card at C
  rw[Finset.card_product,Finset.card_range] at C
  exact Nat.le_antisymm (actual_multiplicity_upper159 b h K j r hb hh hK (by omega) hr) C

/-- Every deficient target is in the top copy of the exact aligned
residue grid. This reduces the exceptional layer search to one band. -/
theorem deficit_top_band159 (b h K y:ℕ) (hb:1 < b) (hh:0 < h) (hK:h≤K)
    (hd:b∣h) (hy:y∈terminalGrid b h K) (hDef:0 < gridDeficit159 b h K y):
    ∃ r∈wordResidues b h,y=b*(b^h*(K-1)+r) := by
  obtain ⟨⟨j,r⟩,hj,rfl⟩:=Finset.mem_image.mp hy
  have hj':j < K:=Finset.mem_range.mp (Finset.mem_product.mp hj).1
  have hrMem:r∈wordResidues b h:=(Finset.mem_product.mp hj).2
  have hr:=residue_bound157 b h r (by omega:0 < b) hrMem
  have hLast:j=K-1:=by
    by_contra hn
    have E:=interior_saturated159 b h K j r hb hh hK hd (by omega) hr
    change 0 < gridDeficit159 b h K (b*(b^h*j+r)) at hDef
    unfold gridDeficit159 at hDef
    rw[grid_capacity_formula159 b h K j r (by omega) hr,E,Nat.sub_self] at hDef
    omega
  exact ⟨r,hrMem,by simp[hLast]⟩

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private def topBand159 (b h K:ℕ):Finset ℕ:=
    (wordResidues b h).image (fun r=>b*(b^h*(K-1)+r))

private theorem top_band_subset159 (b h K:ℕ) (hK:0 < K):
    topBand159 b h K⊆terminalGrid b h K := by
  intro y hy
  obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨(K-1,r),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),hr⟩,rfl⟩

private theorem aligned_ceil159 (b h:ℕ) (hb:0 < b) (hd:b∣h):
    (h+b-1)/b=h/b := by
  obtain ⟨q,rfl⟩:=hd
  rw[show b*q+b-1=b*q+(b-1) by omega,Nat.mul_add_div hb,Nat.div_eq_of_lt (by omega:b-1 < b),add_zero,Nat.mul_div_cancel_left _ hb]

/-- The sum of the deficits in the single top band is exactly h/b.
The other K−1 copies carry no deficit at all. -/
theorem top_band_deficit159 (b h K:ℕ) (hb:1 < b) (hh:0 < h) (hK:h≤K) (hd:b∣h):
    ∑ y∈topBand159 b h K,gridDeficit159 b h K y=h/b := by
  have E:∑ y∈topBand159 b h K,gridDeficit159 b h K y=
      ∑ y∈terminalGrid b h K,gridDeficit159 b h K y:=by
    apply Finset.sum_subset (top_band_subset159 b h K (by omega))
    intro y hy hn
    by_contra hPos
    obtain ⟨r,hr,hEq⟩:=deficit_top_band159 b h K y hb hh hK hd hy (by omega)
    exact hn (Finset.mem_image.mpr ⟨r,hr,hEq.symm⟩)
  rw[E,total_deficit159 b h K hb hh hK,aligned_ceil159 b h (by omega) hd]

/-- For an aligned checkpoint the missing states of any single input
slice lie in the top band and number at most h/b. -/
theorem aligned_slice_missing159 (b h K v:ℕ) (hb:1 < b) (hh:0 < h) (hK:h≤K)
    (hd:b∣h) (hv:v < b):
    sliceMissing159 b h K v⊆topBand159 b h K ∧ (sliceMissing159 b h K v).card≤h/b := by
  refine ⟨?_,?_⟩
  · intro y hy
    obtain ⟨hG,hNot⟩:=Finset.mem_filter.mp hy
    have hPos:0 < gridDeficit159 b h K y:=by
      by_contra hn
      exact hNot (saturated_slice159 b h K v y hb hh hK hv hG (by omega))
    obtain ⟨r,hr,hE⟩:=deficit_top_band159 b h K y hb hh hK hd hG hPos
    exact Finset.mem_image.mpr ⟨r,hr,hE.symm⟩
  · rw[←aligned_ceil159 b h (by omega) hd]
    exact slice_missing_card159 b h K v hb hh hK hv

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- The gap at a boundary fails exactly at a zero gap, or at a
maximal last digit followed by a failing reverse gap. -/
private def boundaryBad161 (b:ℕ):ℕ→ℕ→ℕ→Prop
  | 0, _, g => g=0
  | k+1,a,g => g=0 ∨ (a%b=b-1 ∧ ∃ g':ℕ,g=b*(g'+1) ∧ boundaryBad161 b k (a/b) g')

private theorem prefix_append161 (b M x k:ℕ):
    prefixWord159 b (k+1) M x=b*prefixWord159 b k M x+
      b*rumorSeq b M x k/(M+k+1) := by
  induction k generalizing M x with
  | zero=>simp[prefixWord159,rumorSeq]
  | succ k ih=>
    let y:=b*x%(M+1)
    let q:=b*x/(M+1)
    have I:=ih (M+1) y
    have E:=shifted_one157 b M x k
    change rumorSeq b (M+1) y k=rumorSeq b M x (1+k) at E
    rw[show 1+k=k+1 by omega] at E
    change q*b^(k+1)+prefixWord159 b (k+1) (M+1) y=
      b*(q*b^k+prefixWord159 b k (M+1) y)+b*rumorSeq b M x (k+1)/(M+(k+1)+1)
    rw[I,E,show M+1+k+1=M+(k+1)+1 by omega,pow_succ]
    ring

private theorem prefix_word_unique161 (b M x k a z:ℕ) (hb:1  <  b)
    (hM:(k+1)*b^(k+1) ≤ M) (ha:a  <  b^k) (hx:x  <  M)
    (hZ:rumorSeq b M x k=z) (hE:z+(M+k+1)*a=b^k*x+wordCode b k a):
    prefixWord159 b k M x=a := by
  let c:=prefixWord159 b k M x
  obtain ⟨hc,_,hF⟩:=prefix_exact159 b M x k hb hx
  change c  <  b^k at hc
  change rumorSeq b M x k+(M+k+1)*c=b^k*x+wordCode b k c at hF
  rw[hZ] at hF
  have hD (t:ℕ)(ht:t  <  b^k):wordCode b k t  <  M+k+1:=by
    have E:=word_code_bound159 b k t (by omega)
    have I:=Nat.mul_le_mul_left k ht.le
    have J:=Nat.pow_le_pow_right (by omega:0  <  b) (show k ≤ k+1 by omega)
    have K:=Nat.mul_le_mul (show k ≤ k+1 by omega) J
    omega
  have haD:=hD a ha
  have hcD:=hD c hc
  change c=a
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · have J:=Nat.mul_le_mul_left (M+k+1) (show c+1 ≤ a by omega)
    nlinarith only[hE,hF,J,haD,Nat.zero_le (wordCode b k c)]
  · have J:=Nat.mul_le_mul_left (M+k+1) (show a+1 ≤ c by omega)
    nlinarith only[hE,hF,J,hcD,Nat.zero_le (wordCode b k a)]

/-- Exact reverse affine lift through one quotient digit. All
integrality comes from the weighted digit code identity. -/
private theorem affine_reverse161 (b M x k a z:ℕ) (hb:1  <  b) (ha:a  <  b^(k+1))
    (hz:z  <  M+k+1) (hE:z+(M+k+2)*a=b^(k+1)*x+wordCode b (k+1) a):
    let L:=M+k+1
    let d:=a%b
    let c:=a/b
    let u:=(z+L*d)/b
    c  <  b^k ∧ u ≤ M+k ∧ b*u=z+L*d ∧
      u+(M+k+1)*c=b^k*x+wordCode b k c := by
  let L:=M+k+1
  let d:=a%b
  let c:=a/b
  let u:=(z+L*d)/b
  have hd:d  <  b:=Nat.mod_lt _ (by omega)
  have hc:c  <  b^k:=by
    apply (Nat.div_lt_iff_lt_mul (by omega:0  <  b)).mpr
    rw[←pow_succ];exact ha
  have hA:d+b*c=a:=Nat.mod_add_div _ _
  have hCode:=low_code159 b k a hb ha
  change wordCode b (k+1) a=d+b*(wordCode b k c+c) at hCode
  have hEq:z+L*d+b*L*c=b*(b^k*x+wordCode b k c):=by
    rw[hCode,pow_succ] at hE
    have E:=congrArg (fun v:ℕ=>(L+1)*v) hA
    change z+(L+1)*a=b^k*b*x+(d+b*(wordCode b k c+c)) at hE
    nlinarith only[hE,E]
  have hMod:(z+L*d)%b=0:=by
    have E:=congrArg (fun v:ℕ=>v%b) hEq
    rw[show b*L*c=b*(L*c) by ring,Nat.add_mul_mod_self_left,Nat.mul_mod_right] at E
    exact E
  have hU:b*u=z+L*d:=by
    have E:=Nat.mod_add_div (z+L*d) b
    rw[hMod,zero_add] at E
    exact E
  have hLift:u+(M+k+1)*c=b^k*x+wordCode b k c:=by
    apply Nat.eq_of_mul_eq_mul_left (show 0  <  b by omega)
    change b*(u+L*c)=b*(b^k*x+wordCode b k c)
    rw[mul_add,hU]
    nlinarith only[hEq]
  have hU':u  <  L:=by
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    rw[hU]
    have I:=Nat.mul_le_mul_left L (show d+1 ≤ b by omega)
    change z < L at hz
    nlinarith only[I,hz]
  exact ⟨hc,by change u ≤ M+k;dsimp[L] at hU';omega,hU,hLift⟩

private theorem actual_reverse161 (b M x k a z:ℕ) (hb:1  <  b)
    (hM:(k+2)*b^(k+2) ≤ M) (ha:a  <  b^(k+1)) (hx:x  <  M)
    (hZ:rumorSeq b M x (k+1)=z) (hE:z+(M+k+2)*a=b^(k+1)*x+wordCode b (k+1) a):
    rumorSeq b M x k=(z+(M+k+1)*(a%b))/b := by
  let y:=rumorSeq b M x k
  let L:=M+k+1
  let q:=b*y/L
  have hA:=prefix_word_unique161 b M x (k+1) a z hb hM ha hx hZ hE
  have hAppend:=prefix_append161 b M x k
  change prefixWord159 b (k+1) M x=b*prefixWord159 b k M x+q at hAppend
  rw[hA] at hAppend
  have hy:y  <  M+k:=(prefix_exact159 b M x k hb hx).2.1
  have hq:q  <  b:=by
    apply (Nat.div_lt_iff_lt_mul (by dsimp[L];omega:0  <  L)).mpr
    apply Nat.mul_lt_mul_of_pos_left _ (by omega:0  <  b)
    dsimp[L];omega
  have hD:=congrArg (fun t:ℕ=>t%b) hAppend
  rw[Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hq] at hD
  have hZ':b*y%L=z:=by
    rw[rumorSeq,show k+1+M=L by dsimp[L];omega] at hZ
    exact hZ
  have E:=Nat.mod_add_div (b*y) L
  change b*y%L+L*q=b*y at E
  rw[hZ',←hD] at E
  change z+L*(a%b)=b*y at E
  change y=(z+L*(a%b))/b
  rw[E,Nat.mul_div_cancel_left _ (by omega:0  <  b)]

/-- Complete criterion for a relaxed affine prefix to be an actual
orbit in the large-layer regime. Only maximal trailing digits can
propagate boundary failure; a nonmaximal digit restores the margin. -/
theorem inverse_exact161 (b M x k a z:ℕ) (hb:1  <  b)
    (hM:(k+1)*b^(k+1) ≤ M) (ha:a  <  b^k) (hz:z ≤ M+k)
    (hE:z+(M+k+1)*a=b^k*x+wordCode b k a):
    (rumorSeq b M x k=z ∧ x  <  M)↔¬boundaryBad161 b k a (M+k-z) := by
  induction k generalizing a z with
  | zero=>
    have h:a=0:=by simpa using ha
    subst a
    simp only[rumorSeq,wordCode,pow_zero,one_mul,mul_zero,add_zero] at hE
    simp only[rumorSeq,boundaryBad161,Nat.add_zero]
    omega
  | succ k ih=>
    let L:=M+k+1
    let d:=a%b
    let c:=a/b
    let u:=(z+L*d)/b
    change z ≤ L at hz
    by_cases hZ:z=L
    · have hBad:boundaryBad161 b (k+1) a (M+(k+1)-z):=by
        rw[boundaryBad161];left;dsimp[L] at hZ;omega
      constructor
      · intro H
        have J:rumorSeq b M x (k+1)  <  M+(k+1):=(prefix_exact159 b M x (k+1) hb H.2).2.1
        rw[H.1] at J;dsimp[L] at hZ;omega
      · intro H;exact (H hBad).elim
    have hzL:z  <  L:=by omega
    obtain ⟨hc,hu,hStep,hPrev⟩:=affine_reverse161 b M x k a z hb ha hzL hE
    change c  <  b^k at hc
    change u ≤ M+k at hu
    change b*u=z+L*d at hStep
    change u+(M+k+1)*c=b^k*x+wordCode b k c at hPrev
    have hM':(k+1)*b^(k+1) ≤ M:=by
      have E:=Nat.pow_le_pow_right (by omega:0  <  b) (show k+1 ≤ k+2 by omega)
      have I:=Nat.mul_le_mul (show k+1 ≤ k+2 by omega) E
      exact I.trans hM
    have hForward:(rumorSeq b M x (k+1)=z ∧ x  <  M)↔(rumorSeq b M x k=u ∧ x  <  M):=by
      constructor
      · intro H;exact ⟨actual_reverse161 b M x k a z hb hM ha H.2 H.1 hE,H.2⟩
      · intro H
        refine ⟨?_,H.2⟩
        rw[rumorSeq,H.1,show k+1+M=L by dsimp[L];omega,hStep,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hzL]
    rw[hForward,ih c u hM' hc hu hPrev]
    change (¬boundaryBad161 b k c (M+k-u))↔¬boundaryBad161 b (k+1) a (M+(k+1)-z)
    have hg:0  <  L-z:=by omega
    by_cases hd:d=b-1
    · have hG:L-z=b*((M+k-u)+1):=by
        have I:=congrArg (fun t:ℕ=>L*t) (Nat.sub_add_cancel (show 1 ≤ b by omega))
        rw[hd] at hStep
        have J:=congrArg (fun t:ℕ=>b*t) (Nat.sub_add_cancel hu)
        have K:L-z+z=L:=Nat.sub_add_cancel hzL.le
        dsimp[L] at *
        nlinarith only[I,J,K,hStep]
      have hBad:boundaryBad161 b (k+1) a (M+(k+1)-z)↔boundaryBad161 b k c (M+k-u):=by
        rw[boundaryBad161]
        change (L-z=0 ∨ (d=b-1 ∧ ∃ g':ℕ,L-z=b*(g'+1) ∧ boundaryBad161 b k c g'))↔_
        rw[hG,hd]
        simp only[true_and]
        constructor
        · rintro (H|⟨g',H,hB⟩)
          · omega
          · have J:=Nat.eq_of_mul_eq_mul_left (show 0 < b by omega) H
            have Eq:g'=M+k-u:=by omega
            simpa only[Eq] using hB
        · intro H;exact Or.inr ⟨M+k-u,rfl,H⟩
      exact not_congr hBad.symm
    · have hD:d+2 ≤ b:=by
        have I:d  <  b:=Nat.mod_lt _ (by omega)
        omega
      have hUmargin:u+(b^(k+1)-1) ≤ M+k:=by
        have J:=Nat.mul_le_mul_left L hD
        have I:b*u+L  <  b*L:=by nlinarith only[J,hStep,hzL]
        have Pow:b*b^(k+1) ≤ L:=by
          have J':b^(k+2) ≤ (k+2)*b^(k+2):=by simpa only[one_mul] using Nat.mul_le_mul_right (b^(k+2)) (show 1 ≤ k+2 by omega)
          rw[←pow_succ']
          have HM2:(k+2)*b^(k+2) ≤ M:=hM
          exact J'.trans (HM2.trans (by dsimp[L];omega))
        have K:b*(u+b^(k+1))  <  b*L:=by nlinarith only[I,Pow]
        have K':u+b^(k+1)  <  L:=Nat.lt_of_mul_lt_mul_left K
        dsimp[L] at K';omega
      have hPrevGood:=inverse_margin159 b M x k c u hb hc hUmargin hPrev
      have hPrevNot:(¬boundaryBad161 b k c (M+k-u)):=(ih c u hM' hc hu hPrev).mp hPrevGood
      have hNowNot:¬boundaryBad161 b (k+1) a (M+(k+1)-z):=by
        rw[boundaryBad161]
        change ¬(L-z=0 ∨ (d=b-1 ∧ _))
        simp[hg.ne',hd]
      exact ⟨fun _=>hNowNot,fun _=>hPrevNot⟩

end PrimeImage155

namespace PrimeImage155

/-- The gap of l consecutive backward maximal digits.
It is b+b²+...+b^l, computed without division. -/
private def maximalGap161 (b:ℕ):ℕ→ℕ
  | 0 => 0
  | l+1 => b*(maximalGap161 b l+1)

private theorem low_remainder161 (b a l:ℕ) (hb:0  <  b):
    a%b^(l+1)=b*((a/b)%b^l)+a%b := by
  let P:=b^l
  let c:=a/b
  let d:=a%b
  let r:=c%P
  have hP:0  <  P:=pow_pos hb _
  have hd:d  <  b:=Nat.mod_lt _ hb
  have hr:r  <  P:=Nat.mod_lt _ hP
  have hA:d+b*c=a:=Nat.mod_add_div _ _
  have hC:r+P*(c/P)=c:=Nat.mod_add_div _ _
  have E:a=(b*P)*(c/P)+(b*r+d):=by
    have H:=congrArg (fun z:ℕ=>b*z) hC
    nlinarith only[hA,H]
  have hB:b*r+d  <  b*P:=by
    have J:=Nat.mul_le_mul_left b (show r+1 ≤ P by omega)
    nlinarith only[J,hd]
  rw[show b^(l+1)=b*P by dsimp[P];rw[pow_succ']]
  change a%(b*P)=b*r+d
  rw[E,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hB]

private theorem max_remainder161 (b a l:ℕ) (hb:1  <  b):
    a%b^(l+1)=b^(l+1)-1 ↔ a%b=b-1 ∧ (a/b)%b^l=b^l-1 := by
  let P:=b^l
  let d:=a%b
  let r:=(a/b)%P
  have hP:0  <  P:=pow_pos (by omega) _
  have hd:d  <  b:=Nat.mod_lt _ (by omega)
  have E:b*P-1=b*(P-1)+(b-1):=by
    have I:=congrArg (fun z:ℕ=>b*z) (Nat.sub_add_cancel (show 1 ≤ P by omega))
    have J:b*P-1+1=b*P:=Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.mul_pos (by omega:0 < b) hP))
    have K:b-1+1=b:=Nat.sub_add_cancel (by omega)
    nlinarith only[I,J,K]
  rw[low_remainder161 b a l (by omega),show b^(l+1)=b*P by dsimp[P];rw[pow_succ'],E]
  change b*r+d=b*(P-1)+(b-1)↔d=b-1∧r=P-1
  constructor
  · intro H
    have J:=congrArg (fun z:ℕ=>z%b) H
    rw[Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt (by omega:b-1  <  b)] at J
    refine ⟨J,?_⟩
    rw[J] at H
    exact Nat.eq_of_mul_eq_mul_left (by omega:0  <  b) (by omega)
  · rintro ⟨h1,h2⟩;rw[h1,h2]

/-- The reverse boundary obstruction is an explicit finite digit
criterion: a low suffix of l maximal digits and the corresponding
geometric gap, including l=0. -/
theorem boundary_criterion161 (b k a g:ℕ) (hb:1  <  b):
    boundaryBad161 b k a g↔∃ l ≤ k,a%b^l=b^l-1 ∧ g=maximalGap161 b l := by
  induction k generalizing a g with
  | zero=>
    rw[boundaryBad161]
    constructor
    · intro H;exact ⟨0,by omega,by simp[Nat.mod_one],by simpa[maximalGap161] using H⟩
    · rintro ⟨l,hl,_,hG⟩
      have h:l=0:=by omega
      simpa only[h,maximalGap161] using hG
  | succ k ih=>
    rw[boundaryBad161]
    constructor
    · rintro (H|⟨hd,g',hG,hBad⟩)
      · exact ⟨0,by omega,by simp[Nat.mod_one],by simpa[maximalGap161] using H⟩
      · obtain ⟨l,hl,hR,hGap⟩:=(ih (a/b) g').mp hBad
        refine ⟨l+1,by omega,(max_remainder161 b a l hb).mpr ⟨hd,hR⟩,?_⟩
        rw[maximalGap161,←hGap,hG]
    · rintro ⟨l,hl,hR,hGap⟩
      cases l with
      | zero => left;simpa[maximalGap161] using hGap
      | succ l => 
        obtain ⟨hd,hRem⟩:=(max_remainder161 b a l hb).mp hR
        right
        refine ⟨hd,maximalGap161 b l,?_,(ih (a/b) (maximalGap161 b l)).mpr ⟨l,by omega,hRem,rfl⟩⟩
        simpa only[maximalGap161] using hGap

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- The canonical earlier seed and the unreduced prefix lift for a
word and two grid coordinates. They are defined independently of any
actual orbit validity test. -/
private def slotStart161 (b h K j w a:ℕ):ℕ:=
    a*b*K+w*K+j-wordCode b (h-1) a/b^h
private def slotPrefix161 (b h K j r w:ℕ):ℕ:=b^h*(w*K+j)+r
private def slotBad161 (b h K j r w a:ℕ):Prop:=
    j+1=K ∧ w+1=b ∧ boundaryBad161 b (h-1) a (b^h-1-r)
private noncomputable def goodSlots161 (b h K j r:ℕ):Finset (ℕ×ℕ):=by
  classical
  exact ((Finset.range b).product (wordFiber157 b h r)).filter
    (fun z=>¬slotBad161 b h K j r z.1 z.2)
private noncomputable def badWordFiber161 (b h r:ℕ):Finset ℕ:=by
  classical
  exact (wordFiber157 b h r).filter (fun a=>boundaryBad161 b (h-1) a (b^h-1-r))

private theorem aligned_size161 (b h K:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K):
    let H:=b^(h+1)*K
    h*b^h ≤ H-h ∧ h  <  H := by
  let P:=b^h
  let H:=b^(h+1)*K
  have hP:0  <  P:=pow_pos (by omega) _
  have hPow:H=b*P*K:=by dsimp[H,P];rw[pow_succ']
  have I:=Nat.mul_le_mul (show 2 ≤ b by omega) hK
  have J:=Nat.mul_le_mul_right P I
  have K':h ≤ h*P:=by simpa only[mul_one] using Nat.mul_le_mul_left h (show 1 ≤ P by omega)
  have E:2*h*P ≤ H:=by nlinarith only[J,hPow]
  have E':h*P+h≤H:=by nlinarith only[E,K']
  change h*P≤H-h ∧ h<H
  exact ⟨by omega,by omega⟩

private theorem slot_affine161 (b h K a j r w:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K)
    (ha:a  <  b^(h-1)) (hj:j < K) (hr:wordCode b (h-1) a%b^h=r) (hw:w < b):
    let H:=b^(h+1)*K
    let P:=b^h
    let z:=slotPrefix161 b h K j r w
    let t:=slotStart161 b h K j w a
    z ≤ H-1 ∧ z+H*a=P*t+wordCode b (h-1) a := by
  let H:=b^(h+1)*K
  let P:=b^h
  let D:=wordCode b (h-1) a
  let c:=D/P
  let z:=slotPrefix161 b h K j r w
  let t:=slotStart161 b h K j w a
  have hP:0  <  P:=pow_pos (by omega) _
  have hK0:0  <  K:=by omega
  have hH:b*P*K=H:=by dsimp[H,P];rw[pow_succ']
  have hD:D ≤ (h-1)*a:=word_code_bound159 b (h-1) a (by omega)
  have hC:c ≤ a*b*K:=by
    have E:=Nat.div_le_self D P
    have J:=Nat.mul_le_mul_right a (show h-1 ≤ K by omega)
    have I:K ≤ b*K:=by simpa only[one_mul] using Nat.mul_le_mul_right K (show 1 ≤ b by omega)
    have V:=Nat.mul_le_mul_right a I
    dsimp[c];nlinarith only[E,hD,J,V]
  have hT:t+c=a*b*K+w*K+j:=by
    change (a*b*K+w*K+j-c)+c=a*b*K+w*K+j
    exact Nat.sub_add_cancel (by omega)
  have hCD:r+P*c=D:=by
    have E:=Nat.mod_add_div D P
    change D%P=r at hr
    rw[hr] at E;exact E
  have hR:r  <  P:=by rw[←hr];exact Nat.mod_lt _ hP
  have hEq:z+H*a=P*t+D:=by
    change P*(w*K+j)+r+H*a=P*t+D
    have E:=congrArg (fun z:ℕ=>P*z) hT
    nlinarith only[E,hCD,hH]
  have hZ:z < H:=by
    have J:=Nat.mul_le_mul_right K (show w+1 ≤ b by omega)
    have L:w*K+j+1 ≤ b*K:=by nlinarith only[J,hj]
    have E:=Nat.mul_le_mul_left P L
    change P*(w*K+j)+r  <  H
    nlinarith only[E,hH,hR]
  exact ⟨by omega,hEq⟩

private theorem slot_margin161 (b h K j r w:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K)
    (hj:j < K) (hr:r  <  b^h) (hw:w < b) (hNot:¬(j+1=K ∧ w+1=b)):
    slotPrefix161 b h K j r w+(b^h-1) ≤ b^(h+1)*K-1 := by
  let H:=b^(h+1)*K
  let P:=b^h
  have hP:0  <  P:=pow_pos (by omega) _
  have hH:0  <  H:=by have J:=aligned_size161 b h K hb hh hK;omega
  have hW:w*K+j+2 ≤ b*K:=by
    by_cases hJ:j+1=K
    · have hW':w+2 ≤ b:=by omega
      have I:=Nat.mul_le_mul_right K hW'
      nlinarith only[I,hJ,hK,hh]
    · have I:=Nat.mul_le_mul_right K (show w+1 ≤ b by omega)
      nlinarith only[I,show j+2 ≤ K by omega]
  have E:=Nat.mul_le_mul_left P hW
  have F:P*(b*K)=H:=by dsimp[P,H];rw[pow_succ'];ring
  have G:P-1+1=P:=Nat.sub_add_cancel (by omega)
  have J:H-1+1=H:=Nat.sub_add_cancel (by omega)
  change r < P at hr
  change P*(w*K+j)+r+(P-1) ≤ H-1
  nlinarith only[E,F,G,J,hr]

private theorem slot_top_gap161 (b h K j r w:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K)
    (hj:j+1=K) (hw:w+1=b) (hr:r < b^h):
    b^(h+1)*K-1-slotPrefix161 b h K j r w=b^h-1-r := by
  let H:=b^(h+1)*K
  let P:=b^h
  let z:=slotPrefix161 b h K j r w
  have hP:0  <  P:=pow_pos (by omega) _
  have hH:P*(b*K)=H:=by dsimp[P,H];rw[pow_succ'];ring
  have hZ:z+P=H+r:=by
    change P*(w*K+j)+r+P=H+r
    have E:=congrArg (fun x:ℕ=>x*K) hw
    have F:=congrArg (fun x:ℕ=>P*x) (show w*K+j+1=b*K by nlinarith only[E,hj])
    nlinarith only[F,hH]
  change H-1-z=P-1-r
  omega

/-- A canonical slot is valid exactly when it is not a top-band
boundary obstruction. This includes every base and all genuinely
aligned checkpoints, not merely the binary residue model. -/
theorem slot_valid161 (b h K a j r w:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K) (hd:b∣h)
    (ha:a  <  b^(h-1)) (hj:j < K) (hr:wordCode b (h-1) a%b^h=r) (hw:w < b):
    let H:=b^(h+1)*K
    let P:=b^h
    let z:=slotPrefix161 b h K j r w
    let t:=slotStart161 b h K j w a
    (rumorSeq b (H-h) (b*t) (h-1)=z ∧ b*t  <  H-h)↔¬slotBad161 b h K j r w a := by
  let H:=b^(h+1)*K
  let P:=b^h
  let z:=slotPrefix161 b h K j r w
  let t:=slotStart161 b h K j w a
  obtain ⟨hZ,hE⟩:=slot_affine161 b h K a j r w hb hh hK ha hj hr hw
  change z ≤ H-1 at hZ
  change z+H*a=P*t+wordCode b (h-1) a at hE
  obtain ⟨hM,hBig⟩:=aligned_size161 b h K hb hh hK
  change h*P ≤ H-h at hM
  change h  <  H at hBig
  have hL:H-h+(h-1)=H-1:=by omega
  have hEq:z+(H-h+(h-1)+1)*a=b^(h-1)*(b*t)+wordCode b (h-1) a:=by
    rw[hL,show H-1+1=H by omega,show b^(h-1)*(b*t)=P*t by
      dsimp[P];rw[show b^h=b^(h-1)*b by rw[←pow_succ,show h-1+1=h by omega]];ring]
    exact hE
  have hM':((h-1)+1)*b^((h-1)+1) ≤ H-h:=by rw[show h-1+1=h by omega];exact hM
  have hZ':z ≤ H-h+(h-1):=by rw[hL];exact hZ
  have hR:r  <  P:=by rw[←hr];exact Nat.mod_lt _ (pow_pos (by omega) _)
  by_cases hTop:j+1=K ∧ w+1=b
  · have E:=inverse_exact161 b (H-h) (b*t) (h-1) a z hb hM' ha hZ' hEq
    rw[hL,slot_top_gap161 b h K j r w hb hh hK hTop.1 hTop.2 hR] at E
    simpa only[slotBad161,hTop.1,hTop.2,true_and] using E
  · have E:=slot_margin161 b h K j r w hb hh hK hj hR hw hTop
    change z+(P-1) ≤ H-1 at E
    have E':z+(b^((h-1)+1)-1) ≤ H-h+(h-1):=by rw[show h-1+1=h by omega,hL];exact E
    have hGood:=inverse_margin159 b (H-h) (b*t) (h-1) a z hb ha E' hEq
    have hNot:¬slotBad161 b h K j r w a:=fun H=>hTop ⟨H.1,H.2.1⟩
    exact ⟨fun _=>hNot,fun _=>hGood⟩

/-- If a slot is valid, its earlier seed belongs to the actual fiber
and its actual prefix word is precisely the prescribed word. -/
private theorem good_slot_actual161 (b h K a j r w:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K) (hd:b∣h)
    (ha:a  <  b^(h-1)) (hj:j < K) (hr:wordCode b (h-1) a%b^h=r) (hw:w < b)
    (hGood:¬slotBad161 b h K j r w a):
    let H:=b^(h+1)*K
    let P:=b^h
    let t:=slotStart161 b h K j w a
    t ∈ actualFiber157 b h K (b*(P*j+r)) ∧
      prefixWord159 b (h-1) (H-h) (b*t)=a ∧
      rumorSeq b (H-h) (b*t) (h-1)=slotPrefix161 b h K j r w := by
  let H:=b^(h+1)*K
  let P:=b^h
  let z:=slotPrefix161 b h K j r w
  let t:=slotStart161 b h K j w a
  obtain ⟨hz,hx⟩:=(slot_valid161 b h K a j r w hb hh hK hd ha hj hr hw).mpr hGood
  change rumorSeq b (H-h) (b*t) (h-1)=z at hz
  change b*t  <  H-h at hx
  obtain ⟨_,hE⟩:=slot_affine161 b h K a j r w hb hh hK ha hj hr hw
  change z+H*a=P*t+wordCode b (h-1) a at hE
  obtain ⟨hM,hBig⟩:=aligned_size161 b h K hb hh hK
  change h*P ≤ H-h at hM
  change h  <  H at hBig
  have hL:H-h+(h-1)=H-1:=by omega
  have hEq:z+(H-h+(h-1)+1)*a=b^(h-1)*(b*t)+wordCode b (h-1) a:=by
    rw[hL,show H-1+1=H by omega,show b^(h-1)*(b*t)=P*t by
      dsimp[P];rw[show b^h=b^(h-1)*b by rw[←pow_succ,show h-1+1=h by omega]];ring]
    exact hE
  have hM':((h-1)+1)*b^((h-1)+1) ≤ H-h:=by rw[show h-1+1=h by omega];exact hM
  have hwA:=prefix_word_unique161 b (H-h) (b*t) (h-1) a z hb hM' ha hx hz hEq
  have hDiv:b∣H-h:=by
    apply Nat.dvd_sub _ hd
    exact ⟨P*K,by dsimp[H,P];rw[pow_succ'];ring⟩
  have ht:t  <  (H-h)/b:=by
    have E:b*((H-h)/b)=H-h:=Nat.mul_div_cancel' hDiv
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    rw[E];exact hx
  have hLast:rumorSeq b (H-h) (b*t) h=b*z%H:=by
    have E:rumorSeq b (H-h) (b*t) (h-1+1)=b*z%H:=by rw[rumorSeq,hz];congr 1;omega
    simpa only[show h-1+1=h by omega] using E
  have hR:r  <  P:=by rw[←hr];exact Nat.mod_lt _ (pow_pos (by omega) _)
  have hTarget:b*z%H=b*(P*j+r):=by
    change b*(P*(w*K+j)+r)%H=b*(P*j+r)
    rw[show H=b*(P*K) by dsimp[H,P];rw[pow_succ'];ring,Nat.mul_mod_mul_left]
    congr 1
    rw[show P*(w*K+j)+r=(P*j+r)+(P*K)*w by ring,Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have J:=Nat.mul_le_mul_right P (show j+1 ≤ K by omega)
    nlinarith only[J,hR]
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,hLast.trans hTarget⟩,hwA,hz⟩

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- The extra slot digit is read from the actual prefix lift at H−1,
not from a guessed starting cylinder. Its second coordinate is the
actual quotient word. -/
private def slotCoord161 (b h K t:ℕ):ℕ×ℕ:=
  (rumorSeq b (b^(h+1)*K-h) (b*t) (h-1)/(b^h*K),
    prefixWord159 b (h-1) (b^(h+1)*K-h) (b*t))

private theorem actual_slot161 (b h K j r t:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K) (hd:b∣h)
    (hj:j < K) (hr:r  <  b^h) (ht:t ∈ actualFiber157 b h K (b*(b^h*j+r))):
    let c:=slotCoord161 b h K t
    c ∈ goodSlots161 b h K j r ∧ t=slotStart161 b h K j c.1 c.2 := by
  classical
  let H:=b^(h+1)*K
  let P:=b^h
  let M:=H-h
  let a:=prefixWord159 b (h-1) M (b*t)
  let z:=rumorSeq b M (b*t) (h-1)
  let w:=z/(P*K)
  let D:=wordCode b (h-1) a
  let c:=D/P
  have hP:0  <  P:=pow_pos (by omega) _
  have hK0:0  <  K:=by omega
  have hPK:0  <  P*K:=Nat.mul_pos hP hK0
  have hH:H=b*(P*K):=by dsimp[H,P];rw[pow_succ'];ring
  have ht':t  <  M/b:=Finset.mem_range.mp (Finset.mem_filter.mp ht).1
  have hY:rumorSeq b M (b*t) h=b*(P*j+r):=(Finset.mem_filter.mp ht).2
  obtain ⟨ha,hz,hE,hF⟩:=aligned_prefix159 b h K t hb hh hK ht'
  change a  <  b^(h-1) at ha
  change z  <  H-1 at hz
  change z+H*a=P*t+D at hE
  have hW:w < b:=by
    apply (Nat.div_lt_iff_lt_mul hPK).mpr
    rw[←hH]
    omega
  have hWord:a ∈ wordFiber157 b h r:=aligned_word_mem159 b h K j r t hb hh hK hj hr ht
  have hR:D%P=r:=(Finset.mem_filter.mp hWord).2
  have hDC:r+P*c=D:=by
    have E:=Nat.mod_add_div D P
    rw[hR] at E;exact E
  have hBig:h  <  H:=(aligned_size161 b h K hb hh hK).2
  have hLast:rumorSeq b M (b*t) h=b*z%H:=by
    have I:rumorSeq b M (b*t) (h-1+1)=b*z%H:=by
      rw[rumorSeq];change b*z%(h-1+1+M)=b*z%H
      congr 1;dsimp[M];omega
    simpa only[show h-1+1=h by omega] using I
  rw[hY,hH,Nat.mul_mod_mul_left] at hLast
  have hRz:z%(P*K)=P*j+r:=(Nat.eq_of_mul_eq_mul_left (show 0 < b by omega) hLast).symm
  have hZ:z=slotPrefix161 b h K j r w:=by
    have E:=Nat.mod_add_div z (P*K)
    rw[hRz] at E
    change P*j+r+P*K*w=z at E
    change z=P*(w*K+j)+r
    nlinarith only[E]
  have hT:t+c=a*b*K+w*K+j:=by
    have E:P*(t+c)=P*(a*b*K+w*K+j):=by
      rw[hH,hZ] at hE
      change P*(w*K+j)+r+b*(P*K)*a=P*t+D at hE
      nlinarith only[hE,hDC]
    exact Nat.eq_of_mul_eq_mul_left hP E
  have hStart:t=slotStart161 b h K j w a:=by
    change t=a*b*K+w*K+j-c
    omega
  have hX:b*t  <  M:=by
    have J:=Nat.mul_lt_mul_of_pos_left ht' (by omega:0 < b)
    have I:=Nat.div_mul_le_self M b
    nlinarith only[J,I]
  have hGood:¬slotBad161 b h K j r w a:=by
    apply (slot_valid161 b h K a j r w hb hh hK hd ha hj hR hW).mp
    change rumorSeq b M (b*slotStart161 b h K j w a) (h-1)=slotPrefix161 b h K j r w ∧
      b*slotStart161 b h K j w a  <  M
    rw[←hStart]
    exact ⟨hZ,hX⟩
  change (w,a) ∈ goodSlots161 b h K j r ∧ t=slotStart161 b h K j w a
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hW,hWord⟩,hGood⟩,hStart⟩

/-- The exact actual fiber is in bijection with the good quotient
word / prefix lift slots. In particular there are no other missing
slots besides the explicit maximal-tail obstruction. -/
theorem exact_good_slots161 (b h K j r:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K) (hd:b∣h)
    (hj:j < K) (hr:r  <  b^h):
    (actualFiber157 b h K (b*(b^h*j+r))).card=(goodSlots161 b h K j r).card := by
  classical
  let A:=actualFiber157 b h K (b*(b^h*j+r))
  let S:=goodSlots161 b h K j r
  let f:=slotCoord161 b h K
  let g:=fun z:ℕ×ℕ=>slotStart161 b h K j z.1 z.2
  have hF (t:ℕ)(ht:t ∈ A):f t ∈ S ∧ t=g (f t):=actual_slot161 b h K j r t hb hh hK hd hj hr ht
  have hFI:Set.InjOn f (↑A):=by
    intro t ht u hu hEq
    have E: t=g (f t):=(hF t ht).2
    have J:u=g (f u):=(hF u hu).2
    rw[hEq] at E
    exact E.trans J.symm
  have hG (z:ℕ×ℕ)(hz:z ∈ S):g z ∈ A ∧ f (g z)=z:=by
    obtain ⟨hmem,hGood⟩:=Finset.mem_filter.mp hz
    obtain ⟨hw,ha⟩:=Finset.mem_product.mp hmem
    have hw':z.1 < b:=Finset.mem_range.mp hw
    obtain ⟨ha',hr'⟩:=Finset.mem_filter.mp ha
    obtain ⟨hT,hA,hZ⟩:=good_slot_actual161 b h K z.2 j r z.1 hb hh hK hd
      (Finset.mem_range.mp ha') hj hr' hw' hGood
    change g z ∈ A at hT
    refine ⟨hT,Prod.ext ?_ ?_⟩
    · change rumorSeq b (b^(h+1)*K-h) (b*g z) (h-1)/(b^h*K)=z.1
      change rumorSeq b (b^(h+1)*K-h) (b*g z) (h-1)=slotPrefix161 b h K j r z.1 at hZ
      rw[hZ]
      dsimp[slotPrefix161]
      rw[show b^h*(z.1*K+j)+r=(b^h*K)*z.1+(b^h*j+r) by ring,
        Nat.mul_add_div (Nat.mul_pos (pow_pos (by omega:0 < b) _) (by omega:0 < K))]
      have H:b^h*j+r < b^h*K:=by
        have I:=Nat.mul_le_mul_right (b^h) (show j+1 ≤ K by omega)
        nlinarith only[I,hr]
      rw[Nat.div_eq_of_lt H,add_zero]
    · exact hA
  have hGI:Set.InjOn g (↑S):=by
    intro z hz w hw hEq
    have E:=congrArg f hEq
    rw[(hG z hz).2,(hG w hw).2] at E
    exact E
  exact Nat.le_antisymm (Finset.card_le_card_of_injOn f (fun t ht=>(hF t ht).1) hFI)
    (Finset.card_le_card_of_injOn g (fun z hz=>(hG z hz).1) hGI)

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private noncomputable def badSlots161 (b h K j r:ℕ):Finset (ℕ×ℕ):=by
  classical
  exact ((Finset.range b).product (wordFiber157 b h r)).filter
    (fun z=>slotBad161 b h K j r z.1 z.2)

private theorem bad_slots_card161 (b h K j r:ℕ) (hb:0  <  b):
    (badSlots161 b h K j r).card=if j+1=K then (badWordFiber161 b h r).card else 0 := by
  classical
  by_cases hj:j+1=K
  · rw[if_pos hj]
    have E:badSlots161 b h K j r=({b-1}:Finset ℕ).product (badWordFiber161 b h r):=by
      ext z
      constructor
      · intro H
        obtain ⟨hMem,hBad⟩:=Finset.mem_filter.mp H
        obtain ⟨hw,ha⟩:=Finset.mem_product.mp hMem
        have hw':z.1 < b:=Finset.mem_range.mp hw
        have hd:z.1+1=b:=hBad.2.1
        exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr (by omega),Finset.mem_filter.mpr ⟨ha,hBad.2.2⟩⟩
      · intro H
        obtain ⟨hw,ha⟩:=Finset.mem_product.mp H
        have hw':z.1=b-1:=Finset.mem_singleton.mp hw
        obtain ⟨ha',hBad⟩:=Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),ha'⟩,hj,by omega,hBad⟩
    rw[E]
    change (({b-1}:Finset ℕ) ×ˢ badWordFiber161 b h r).card=_
    rw[Finset.card_product,Finset.card_singleton,one_mul]
  · rw[if_neg hj]
    have E:badSlots161 b h K j r=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hj (Finset.mem_filter.mp hz).2.1
    rw[E,Finset.card_empty]

/-- The actual multiplicity at any aligned lift is given exactly by
b times the word fiber minus the boundary words, only at the top lift. -/
theorem exact_fiber_count161 (b h K j r:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K) (hd:b∣h)
    (hj:j < K) (hr:r  <  b^h):
    (actualFiber157 b h K (b*(b^h*j+r))).card+
      (if j+1=K then (badWordFiber161 b h r).card else 0)=b*(wordFiber157 b h r).card := by
  classical
  let S:Finset (ℕ×ℕ):=(Finset.range b).product (wordFiber157 b h r)
  have E:=Finset.card_filter_add_card_filter_not (s:=S) (fun z=>slotBad161 b h K j r z.1 z.2)
  change (badSlots161 b h K j r).card+(goodSlots161 b h K j r).card=S.card at E
  rw[bad_slots_card161 b h K j r (by omega),←exact_good_slots161 b h K j r hb hh hK hd hj hr] at E
  change _=((Finset.range b) ×ˢ wordFiber157 b h r).card at E
  rw[Finset.card_product,Finset.card_range] at E
  omega

/-- The exact multiplicity deficit at the top lift is a word count
that depends only on b,h,r, not on the number K of grid copies. -/
theorem exact_top_deficit161 (b h K r:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K) (hd:b∣h) (hr:r  <  b^h):
    gridDeficit159 b h K (b*(b^h*(K-1)+r))=(badWordFiber161 b h r).card := by
  have E:=exact_fiber_count161 b h K (K-1) r hb hh hK hd (by omega) hr
  rw[if_pos (by omega:K-1+1=K)] at E
  unfold gridDeficit159
  rw[grid_capacity_formula159 b h K (K-1) r (by omega) hr]
  omega

private noncomputable def badWords161 (b h:ℕ):Finset ℕ:=by
  classical
  exact (Finset.range (b^(h-1))).filter
    (fun a=>boundaryBad161 b (h-1) a (b^h-1-wordCode b (h-1) a%b^h))

private theorem bad_word_partition161 (b h:ℕ):
    (badWords161 b h).card=∑ r ∈ wordResidues b h,(badWordFiber161 b h r).card := by
  classical
  let S:=badWords161 b h
  let f:=fun a:ℕ=>wordCode b (h-1) a%b^h
  have M:Set.MapsTo f (↑S) (↑(wordResidues b h)):=by
    intro a ha
    exact Finset.mem_image.mpr ⟨a,(Finset.mem_filter.mp ha).1,rfl⟩
  have E:=Finset.card_eq_sum_card_fiberwise M
  change S.card=∑ r ∈ wordResidues b h,(S.filter (fun a=>f a=r)).card at E
  rw[E]
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  ext a
  dsimp[S,badWords161,badWordFiber161,wordFiber157,f]
  simp only[Finset.mem_filter]
  constructor
  · rintro ⟨⟨hA,hBad⟩,hR⟩
    rw[hR] at hBad
    exact ⟨⟨hA,hR⟩,hBad⟩
  · rintro ⟨⟨hA,hR⟩,hBad⟩
    rw[←hR] at hBad
    exact ⟨⟨hA,hBad⟩,hR⟩

/-- There are exactly h/b obstructed weighted words at genuine
alignment. The count is independent of K, as is the explicit
maximal-suffix criterion for membership. -/
theorem bad_word_count161 (b h:ℕ) (hb:1  <  b) (hh:0  <  h) (hd:b∣h):
    (badWords161 b h).card=h/b := by
  classical
  let F:=fun r:ℕ=>b*(b^h*(h-1)+r)
  have hInj:Set.InjOn F (↑(wordResidues b h)):=by
    intro r hr s hs hEq
    have E:=Nat.eq_of_mul_eq_mul_left (show 0 < b by omega) hEq
    change b^h*(h-1)+r=b^h*(h-1)+s at E
    omega
  have E:=top_band_deficit159 b h h hb hh le_rfl hd
  change ∑ y ∈ (wordResidues b h).image F,gridDeficit159 b h h y=h/b at E
  rw[Finset.sum_image hInj] at E
  have Q:∀ r ∈ wordResidues b h,gridDeficit159 b h h (F r)=(badWordFiber161 b h r).card:=by
    intro r hr
    exact exact_top_deficit161 b h h r hb hh le_rfl hd (residue_bound157 b h r (by omega) hr)
  rw[Finset.sum_congr rfl Q] at E
  rw[bad_word_partition161]
  exact E

/-- Kernel-checkable geometric criterion for every word counted in
the exact deficit. This is purely arithmetic, without running a
trajectory or introducing a new open hypothesis. -/
theorem bad_word_mem161 (b h a:ℕ) (hb:1  <  b):
    a ∈ badWords161 b h↔a < b^(h-1) ∧
      ∃ l ≤ h-1,a%b^l=b^l-1 ∧ b^h-1-wordCode b (h-1) a%b^h=maximalGap161 b l := by
  classical
  unfold badWords161
  rw[Finset.mem_filter,Finset.mem_range,boundary_criterion161 b (h-1) a _ hb]

end PrimeImage155

namespace PrimeImage155

/-- The arithmetic obstruction has a direct executable check. -/
private def boundaryCheck161 (b k a g:ℕ):Bool:=
    (List.range (k+1)).any (fun l=>decide (a%b^l=b^l-1 ∧ g=maximalGap161 b l))

theorem boundary_check_correct161 (b k a g:ℕ) (hb:1 < b):
    boundaryCheck161 b k a g=true↔boundaryBad161 b k a g := by
  rw[boundary_criterion161 b k a g hb]
  unfold boundaryCheck161
  rw[List.any_eq_true]
  constructor
  · rintro ⟨l,hl,hE⟩
    exact ⟨l,by have J:=List.mem_range.mp hl;omega,of_decide_eq_true hE⟩
  · rintro ⟨l,hl,hR,hG⟩
    exact ⟨l,List.mem_range.mpr (by omega),decide_eq_true_eq.mpr ⟨hR,hG⟩⟩

private def computableBadWords161 (b h:ℕ):Finset ℕ:=
  (Finset.range (b^(h-1))).filter
    (fun a=>boundaryCheck161 b (h-1) a (b^h-1-wordCode b (h-1) a%b^h)=true)

/-- The exact universal missing-word count can be evaluated using
only natural-number arithmetic and a bounded digit search. -/
theorem computable_bad_words161 (b h:ℕ) (hb:1 < b) (hh:0 < h) (hd:b∣h):
    (computableBadWords161 b h).card=h/b := by
  classical
  have E:computableBadWords161 b h=badWords161 b h:=by
    ext a
    unfold computableBadWords161 badWords161
    rw[Finset.mem_filter,Finset.mem_filter,boundary_check_correct161 b (h-1) a _ hb]
  rw[E,bad_word_count161 b h hb hh hd]

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- Every deficient endpoint is an explicit geometric distance
from the upper boundary, not just an arbitrary top-band residue. -/
theorem deficit_geometric161 (b h K y:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K)
    (hd:b∣h) (hy:y ∈ terminalGrid b h K) (hDef:0  <  gridDeficit159 b h K y):
    ∃ m:ℕ,0  <  m ∧ m ≤ h ∧ y=b^(h+1)*K-maximalGap161 b m := by
  classical
  obtain ⟨r,hr,hEq⟩:=deficit_top_band159 b h K y hb hh hK hd hy hDef
  have hr':r  <  b^h:=residue_bound157 b h r (by omega) hr
  rw[hEq,exact_top_deficit161 b h K r hb hh hK hd hr'] at hDef
  obtain ⟨a,ha⟩:=Finset.card_pos.mp hDef
  have hBad:boundaryBad161 b (h-1) a (b^h-1-r):=(Finset.mem_filter.mp ha).2
  obtain ⟨l,hl,_,hGap⟩:=(boundary_criterion161 b (h-1) a (b^h-1-r) hb).mp hBad
  refine ⟨l+1,by omega,by omega,?_⟩
  have E:maximalGap161 b (l+1)=b*(b^h-r):=by rw[maximalGap161,←hGap,show b^h-1-r+1=b^h-r by omega]
  rw[hEq,E]
  have I:=congrArg (fun x:ℕ=>b^h*x) (Nat.sub_add_cancel (show 1 ≤ K by omega))
  have J:=congrArg (fun x:ℕ=>b*x) (Nat.sub_add_cancel hr'.le)
  have Q:=congrArg (fun x:ℕ=>b*x) I
  have H:b^(h+1)*K=b*(b^h*K):=by rw[pow_succ'];ring
  have Z:b*(b^h*(K-1)+r)+b*(b^h-r)=b^(h+1)*K:=by nlinarith only[Q,J,H]
  omega

private theorem maxgap_pos161 (b m:ℕ) (hb:0  <  b) (hm:0  <  m):0  <  maximalGap161 b m := by
  obtain ⟨l,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  rw[maximalGap161]
  positivity
private theorem maxgap_mono161 (b:ℕ) (hb:0  <  b):Monotone (maximalGap161 b) := by
  apply monotone_nat_of_le_succ
  intro n
  rw[maximalGap161]
  have E:=Nat.mul_le_mul_right (maximalGap161 b n+1) (show 1 ≤ b by omega)
  omega

/-- A geometric boundary gap remains geometric until it meets the
moving modulus. The condition ensures no wrap of the gap itself. -/
theorem maxgap_orbit161 (b H m t:ℕ) (hb:1  <  b) (hm:0  <  m)
    (hG:maximalGap161 b (m+t) < H):
    rumorSeq b H (H-maximalGap161 b m) t=H+t-maximalGap161 b (m+t) := by
  induction t with
  | zero => simp[rumorSeq]
  | succ t ih => 
    let N:=H+t
    let g:=maximalGap161 b (m+t)
    let G:=maximalGap161 b (m+t+1)
    have hG':G < H:=by dsimp[G];rw[show m+t+1=m+(t+1) by omega];exact hG
    have hg:g ≤ G:=maxgap_mono161 b (by omega) (by omega)
    have hG0:0  <  G:=maxgap_pos161 b _ (by omega) (by omega)
    have hRec:G=b*(g+1):=by dsimp[G,g];rw[maximalGap161]
    have hPrev:rumorSeq b H (H-maximalGap161 b m) t=N-g:=ih (hg.trans_lt hG')
    have hGN:G ≤ N+1:=by dsimp[N];omega
    have hgN:g ≤ N:=by dsimp[N];omega
    have E:b*(N-g)=(N+1)*(b-1)+(N+1-G):=by
      zify[hgN,hGN,show 1 ≤ b by omega]
      have R:(G:ℤ)=(b:ℤ)*(g+1):=by exact_mod_cast hRec
      nlinarith only[R]
    rw[rumorSeq,hPrev,show t+1+H=N+1 by dsimp[N];omega,E,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega:N+1-G < N+1)]
    change N+1-G=H+(t+1)-maximalGap161 b (m+(t+1))
    rw[show m+(t+1)=m+t+1 by omega]
    dsimp[N,G];omega

private theorem no_wrap161 (b M x t:ℕ) (hb:1  <  b) (h:b^t*x < M):
    rumorSeq b M x t=b^t*x := by
  induction t with
  | zero => simp[rumorSeq]
  | succ t ih => 
    have I:=Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by omega:0 < b) (show t ≤ t+1 by omega))
    have hPrev:b^t*x  <  M:=I.trans_lt h
    rw[rumorSeq,ih hPrev,show b*(b^t*x)=b^(t+1)*x by rw[pow_succ'];ring]
    exact Nat.mod_eq_of_lt (by omega)

/-- All exceptional geometric endpoints can be brought to the same
future layer H+N as explicit small arithmetic seeds. -/
theorem geometric_common161 (b H h N m:ℕ) (hb:1  <  b) (hm:0  <  m) (hmh:m ≤ h)
    (hN:h ≤ N) (hG:maximalGap161 b N  <  H)
    (hSmall:b^h*(H-maximalGap161 b N+N) < H):
    rumorSeq b H (H-maximalGap161 b m) N=b^m*(H-maximalGap161 b N+N-m) := by
  let t:=N-m
  let x:=H-maximalGap161 b N+N-m
  have hT:m+t=N:=by dsimp[t];omega
  have hFirst:rumorSeq b H (H-maximalGap161 b m) t=x:=by
    have E:=maxgap_orbit161 b H m t hb hm (by rw[hT];exact hG)
    rw[hT] at E
    dsimp[t,x] at *
    omega
  have hBound:b^m*x  <  H+t:=by
    have I:=Nat.pow_le_pow_right (by omega:0 < b) hmh
    have J:x ≤ H-maximalGap161 b N+N:=by dsimp[x];omega
    exact (Nat.mul_le_mul I J).trans_lt (by omega)
  have E:=shifted155 b H (H-maximalGap161 b m) t m
  rw[hFirst,no_wrap161 b (H+t) x m hb hBound,show t+m=N by omega] at E
  exact E.symm

private theorem maxgap_pow_lower161 (b n:ℕ) (hb:0  <  b) (hn:0  <  n):b^n ≤ maximalGap161 b n := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  induction t with
  | zero => simp[maximalGap161]
  | succ t ih => 
    have I:b^(t+1) ≤ maximalGap161 b (t+1):=ih (by omega)
    have E:=Nat.mul_le_mul_left b (show b^(t+1) ≤ maximalGap161 b (t+1)+1 by omega)
    rw[←pow_succ'] at E
    exact E

private theorem round_gap161 (b h N:ℕ) (hb:1  <  b):
    let P:=b^(h+1)
    let K:=maximalGap161 b N/P+1
    let H:=P*K
    maximalGap161 b N  <  H ∧ H-maximalGap161 b N ≤ P := by
  let P:=b^(h+1)
  let G:=maximalGap161 b N
  let K:=G/P+1
  let H:=P*K
  have hP:0  <  P:=pow_pos (by omega) _
  have E:=Nat.mod_add_div G P
  have hr:G%P < P:=Nat.mod_lt _ hP
  have hEq:H+G%P=G+P:=by dsimp[H,K];nlinarith only[E]
  change G  <  H ∧ H-G ≤ P
  omega

private theorem pow_gt_linear161 (t:ℕ):4*(t+5) < 2^(t+5) := by
  induction t with
  | zero => decide
  | succ t ih => 
    rw[show t+1+5=t+5+1 by omega,pow_succ]
    omega
private theorem pow_ge_index161 (b n:ℕ) (hb:1  <  b):n ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih => 
    have H:0 < b^n:=pow_pos (by omega) _
    have I:=Nat.mul_le_mul_left (b^n) (show 2 ≤ b by omega)
    rw[pow_succ]
    omega

/-- There are arbitrarily late aligned checkpoints whose top-band
geometric exceptions all reach a small explicit common-layer cohort.
The rounding error H-G_N is at most b^(h+1), independent of N. -/
theorem available_round_checkpoints161 (b h L:ℕ) (hb:1  <  b) (hh:0  <  h):
    ∃ N K:ℕ,h ≤ N ∧ h ≤ K ∧ L+h+b ≤ b^(h+1)*K ∧
      maximalGap161 b N  <  b^(h+1)*K ∧
      b^(h+1)*K-maximalGap161 b N ≤ b^(h+1) ∧
      b^h*(b^(h+1)*K-maximalGap161 b N+N) < b^(h+1)*K := by
  let T:=L+h+b+10
  let N:=T+T
  let P:=b^(h+1)
  let G:=maximalGap161 b N
  let K:=G/P+1
  let H:=P*K
  obtain ⟨hG,hRound⟩:=round_gap161 b h N hb
  change G  <  H at hG
  change H-G ≤ P at hRound
  have hT:T≥5:=by dsimp[T];omega
  have E:=pow_gt_linear161 (T-5)
  rw[show T-5+5=T by omega] at E
  have I:=Nat.pow_le_pow_left (show 2 ≤ b by omega) T
  have hBig:2*N  <  b^T:=by dsimp[N];omega
  have J:=Nat.pow_le_pow_right (by omega:0 < b) (show h+2 ≤ T by dsimp[T];omega)
  have hTwo:2*P ≤ b^T:=by
    have K':=Nat.mul_le_mul_right P (show 2 ≤ b by omega)
    have E':b^(h+2)=b*P:=by dsimp[P];rw[show h+2=h+1+1 by omega,pow_succ']
    rw[E'] at J
    omega
  have hSum:P+N  <  b^T:=by omega
  have hPow:b^N=b^T*b^T:=by dsimp[N];rw[pow_add]
  have hB:=Nat.pow_le_pow_right (by omega:0 < b) (show h ≤ T by dsimp[T];omega)
  have hGpow:b^N ≤ G:=maxgap_pow_lower161 b N (by omega) (by dsimp[N,T];omega)
  have hScale:b^h*(P+N) < b^N:=by
    have A:=Nat.mul_lt_mul_of_pos_left hSum (pow_pos (by omega:0 < b) h)
    have B:=Nat.mul_le_mul_right (b^T) hB
    rw[hPow]
    exact A.trans_le B
  have hSmall:b^h*(H-G+N) < H:=by
    have A:=Nat.mul_le_mul_left (b^h) (show H-G+N ≤ P+N by omega)
    exact A.trans_lt ((hScale.trans_le hGpow).trans hG)
  have hKh:h ≤ K:=by
    have E:=Nat.mul_le_mul_right P (pow_ge_index161 b h hb)
    have J:=Nat.mul_le_mul_left (b^h) (show P ≤ P+N by omega)
    have K':P*h  <  H:=by nlinarith only[E,J,hScale,hGpow,hG]
    exact (Nat.lt_of_mul_lt_mul_left (show P*h < P*K from K')).le
  have hLate:L+h+b ≤ H:=by
    have E:=pow_ge_index161 b N hb
    dsimp[N,T] at *
    omega
  exact ⟨N,K,by dsimp[N,T];omega,hKh,hLate,hG,hRound,hSmall⟩

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- Weighted code of the maximal k-digit word, paired with its
maximal reverse gap. -/
private theorem maxword_sum161 (b k:ℕ) (hb:1  <  b):
    wordCode b k (b^k-1)+maximalGap161 b k+1=(k+1)*b^k := by
  induction k with
  | zero => simp[wordCode,maximalGap161]
  | succ k ih => 
    let P:=b^k
    let a:=b^(k+1)-1
    have hP:0  <  P:=pow_pos (by omega) _
    have hPow:b^(k+1)=b*P:=by dsimp[P];rw[pow_succ']
    have ha:a  <  b^(k+1):=by dsimp[a];have J:0  <  b^(k+1):=pow_pos (by omega) _;omega
    have hR:a%b^(k+1)=b^(k+1)-1:=by rw[Nat.mod_eq_of_lt ha]
    obtain ⟨hD,hC⟩:=(max_remainder161 b a k hb).mp hR
    have hc:a/b  <  P:=by
      apply (Nat.div_lt_iff_lt_mul (by omega:0  <  b)).mpr
      rw[mul_comm,←hPow];exact ha
    change (a/b)%P=P-1 at hC
    rw[Nat.mod_eq_of_lt hc] at hC
    have hCode:=low_code159 b k a hb ha
    rw[hD,hC] at hCode
    change wordCode b (k+1) a=b-1+b*(wordCode b k (P-1)+(P-1)) at hCode
    change wordCode b (k+1) a+maximalGap161 b (k+1)+1=(k+2)*b^(k+1)
    rw[hCode,maximalGap161,hPow]
    change wordCode b k (P-1)+maximalGap161 b k+1=(k+1)*P at ih
    have I:=congrArg (fun z:ℕ=>b*z) ih
    have J:=congrArg (fun z:ℕ=>b*z) (Nat.sub_add_cancel (show 1 ≤ P by omega))
    have K:b-1+1=b:=Nat.sub_add_cancel (by omega)
    nlinarith only[I,J,K]

private theorem maxword_bad_short161 (b:ℕ) (hb:1  <  b):b^(b-1)-1 ∈ badWords161 b b := by
  let P:=b^b
  let a:=b^(b-1)-1
  let G:=maximalGap161 b (b-1)
  have hP:0  <  b^(b-1):=pow_pos (by omega) _
  have ha:a  <  b^(b-1):=by dsimp[a];omega
  have E:=maxword_sum161 b (b-1) hb
  rw[show b-1+1=b by omega,←pow_succ',show b-1+1=b by omega] at E
  change wordCode b (b-1) a+G+1=P at E
  have hD:wordCode b (b-1) a  <  P:=by omega
  apply (bad_word_mem161 b b a hb).mpr
  refine ⟨ha,b-1,le_rfl,?_⟩
  constructor
  · rw[Nat.mod_eq_of_lt ha]
  · change P-1-wordCode b (b-1) a%P=G
    rw[Nat.mod_eq_of_lt hD]
    omega

/-- At the shortest genuinely aligned length h=b there is exactly
one obstructed word: the all-maximal word of length b−1. -/
theorem one_bad_short161 (b:ℕ) (hb:1  <  b):badWords161 b b={b^(b-1)-1} := by
  classical
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (maxword_bad_short161 b hb))
  rw[Finset.card_singleton,bad_word_count161 b b hb (by omega) (dvd_refl b),Nat.div_self (by omega:0  <  b)]

/-- For h=b every deficient target is the same single geometric
endpoint H−(b+b²+...+b^b), for any b and any K≥b. -/
theorem short_deficit_geometric161 (b K y:ℕ) (hb:1  <  b) (hK:b ≤ K)
    (hy:y ∈ terminalGrid b b K) (hDef:0  <  gridDeficit159 b b K y):
    y=b^(b+1)*K-maximalGap161 b b := by
  classical
  obtain ⟨r,hr,hEq⟩:=deficit_top_band159 b b K y hb (by omega) hK (dvd_refl b) hy hDef
  have hr':r  <  b^b:=residue_bound157 b b r (by omega) hr
  rw[hEq,exact_top_deficit161 b b K r hb (by omega) hK (dvd_refl b) hr'] at hDef
  obtain ⟨a,ha⟩:=Finset.card_pos.mp hDef
  obtain ⟨hA,hBad⟩:=Finset.mem_filter.mp ha
  obtain ⟨hRange,hR⟩:=Finset.mem_filter.mp hA
  have hB:a ∈ badWords161 b b:=by
    apply Finset.mem_filter.mpr
    refine ⟨hRange,?_⟩
    rw[hR]
    exact hBad
  rw[one_bad_short161 b hb] at hB
  have hMax:a=b^(b-1)-1:=Finset.mem_singleton.mp hB
  rw[hMax] at hR
  have E:=maxword_sum161 b (b-1) hb
  rw[show b-1+1=b by omega,←pow_succ',show b-1+1=b by omega] at E
  have D:wordCode b (b-1) (b^(b-1)-1)  <  b^b:=by omega
  rw[Nat.mod_eq_of_lt D] at hR
  have hGap:maximalGap161 b b=b*(b^b-r):=by
    rw[show maximalGap161 b b=maximalGap161 b (b-1+1) by rw[show b-1+1=b by omega],maximalGap161]
    have J:maximalGap161 b (b-1)+1=b^b-r:=by omega
    rw[J]
  rw[hEq,hGap]
  have I:=congrArg (fun x:ℕ=>b^b*x) (Nat.sub_add_cancel (show 1 ≤ K by omega))
  have J:=congrArg (fun x:ℕ=>b*x) (Nat.sub_add_cancel hr'.le)
  have Q:=congrArg (fun x:ℕ=>b*x) I
  have H:b^(b+1)*K=b*(b^b*K):=by rw[pow_succ'];ring
  have Z:b*(b^b*(K-1)+r)+b*(b^b-r)=b^(b+1)*K:=by nlinarith only[Q,J,H]
  omega

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- In base two the maximal geometric gap is exactly 2^(n+1)-2. -/
private theorem binary_gap161 (n:ℕ):maximalGap161 2 n+2=2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih => rw[maximalGap161,show n+1+1=n+1+1 by rfl,pow_succ];omega

private theorem binary_small_bound161 (n:ℕ):4*(n+4+2) < 2^(n+4+1) := by
  induction n with
  | zero => decide
  | succ n ih => 
    have E:2^(n+1+4+1)=2^(n+4+1)*2:=by
      rw[show n+1+4+1=n+4+1+1 by omega,pow_succ (2:ℕ) (n+4+1)]
    rw[E]
    omega

/-- For the shortest binary aligned window the only deficient
endpoint is H−6. At H=2^(N+1), N≥4, it reaches the common layer
H+N at the exceptionally simple seed 4N. -/
theorem binary_short_return161 (N:ℕ) (hN:4 ≤ N):
    rumorSeq 2 (2^(N+1)) (2^(N+1)-6) N=4*N := by
  let H:=2^(N+1)
  have hG:maximalGap161 2 N+2=H:=binary_gap161 N
  have hG':maximalGap161 2 N  <  H:=by omega
  have hDiff:H-maximalGap161 2 N=2:=by omega
  have E:=binary_small_bound161 (N-4)
  rw[show N-4+4=N by omega] at E
  have hSmall:2^2*(H-maximalGap161 2 N+N) < H:=by
    rw[hDiff]
    change 4*(2+N) < H
    dsimp[H];omega
  have R:=geometric_common161 2 H 2 N 2 (by decide) (by decide) le_rfl (by omega) hG' hSmall
  have G2:maximalGap161 2 2=6:=by decide
  rw[G2,hDiff] at R
  norm_num at R
  exact R

/-- The actual unique deficient endpoint at the shortest binary
checkpoint is reduced to a one-parameter family of small seeds. -/
theorem binary_deficient_return161 (N K y:ℕ) (hN:4 ≤ N) (hK:K=2^(N-2))
    (hy:y∈terminalGrid 2 2 K) (hDef:0 < gridDeficit159 2 2 K y):
    rumorSeq 2 (2^3*K) y N=4*N := by
  have K2:2 ≤ K:=by
    rw[hK]
    have I:=Nat.pow_le_pow_right (by decide:0 < (2:ℕ)) (show 1≤N-2 by omega)
    simpa only[pow_one] using I
  have E:=short_deficit_geometric161 2 K y (by decide) K2 hy hDef
  have G:maximalGap161 2 2=6:=by decide
  rw[G] at E
  have H:2^3*K=2^(N+1):=by rw[hK,←pow_add,show 3+(N-2)=N+1 by omega]
  change y=2^3*K-6 at E
  rw[E,H]
  exact binary_short_return161 N hN

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- A three-step zero itinerary, corresponding to quotient digits
1,0,1. No eventual-termination assumption is used. -/
theorem binary_three_hit163 (Q S:ℕ) (hS:0 < S) (hE:27*S=5*Q+7):
    rumorSeq 2 (Q+S) (4*S) 3=0:=by
  let y:=7*S-Q-1
  have hY:7*S=Q+1+y:=by dsimp[y];omega
  have hYlt:y < Q+S+1:=by omega
  have hYlt2:2*y < Q+S+2:=by omega
  have hYeq:2*(2*y)=Q+S+3:=by omega
  have hStep1:rumorSeq 2 (Q+S) (4*S) 1=y:=by
    simp only[rumorSeq]
    have I:2*(4*S)=(1+(Q+S))+y:=by omega
    rw[I,Nat.add_mod,Nat.mod_self,zero_add,Nat.mod_mod]
    apply Nat.mod_eq_of_lt
    omega
  have hStep2:rumorSeq 2 (Q+S) (4*S) 2=2*y:=by
    change (2*rumorSeq 2 (Q+S) (4*S) 1)%(2+(Q+S))=2*y
    rw[hStep1]
    exact Nat.mod_eq_of_lt (by omega)
  change (2*rumorSeq 2 (Q+S) (4*S) 2)%(3+(Q+S))=0
  rw[hStep2,hYeq,show 3+(Q+S)=Q+S+3 by omega,Nat.mod_self]

private theorem large_pow163 (N:ℕ) (hN:8 ≤ N):32*(N+1) < 2^(N+1):=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hN
  induction j with
  | zero=>decide
  | succ j ih=>
    rw[show 8+(j+1)+1=(8+j+1)+1 by omega,pow_succ]
    omega

private theorem checkpoint_congruence163 (l:ℕ):
    let N:=37+72*l
    let Q:=2^(N+1)
    Q%27=4 ∧ Q%8=0 := by
  dsimp only
  have A:(2:ℕ)^38≡4 [MOD 27]:=by decide
  have B:(2:ℕ)^72≡1 [MOD 27]:=by decide
  have C:=B.pow l
  have D:=A.mul C
  rw[←pow_mul,←pow_add,one_pow,mul_one] at D
  constructor
  · have E:37+72*l+1=38+72*l:=by omega
    rw[E]
    exact D
  · have H:(2:ℕ)^3∣2^(37+72*l+1):=pow_dvd_pow 2 (by omega)
    exact Nat.mod_eq_zero_of_dvd H

/-- A cofinal arithmetic family of shortest binary checkpoints.
The residual seed is 4S, with 27S=5·2^(N+1)+7. It terminates
after exactly the fixed three-step itinerary (at most three steps).
The modulus H is divisible by 8 and the full common-return
inequality is satisfied. -/
theorem binary_checkpoint163 (l:ℕ):
    let N:=37+72*l
    let Q:=2^(N+1)
    let S:=(5*Q+7)/27
    let H:=Q+S-N
    let K:=H/8
    4 ≤ N ∧ 2 ≤ K ∧ l+4 ≤ 8*K ∧ H=8*K ∧
    maximalGap161 2 N < H ∧ 4*(H-maximalGap161 2 N+N) < H ∧
    rumorSeq 2 (H+N) (4*(H-maximalGap161 2 N+N-2)) 3=0 := by
  dsimp only
  let N:=37+72*l
  let Q:=2^(N+1)
  let S:=(5*Q+7)/27
  let H:=Q+S-N
  let K:=H/8
  change 4 ≤ N ∧ 2 ≤ K ∧ l+4 ≤ 8*K ∧ H=8*K ∧
    maximalGap161 2 N < H ∧ 4*(H-maximalGap161 2 N+N) < H ∧
    rumorSeq 2 (H+N) (4*(H-maximalGap161 2 N+N-2)) 3=0
  have hN:37 ≤ N:=by dsimp[N];omega
  have hL:l+37 ≤ N:=by dsimp[N];omega
  have hQ:32*(N+1) < Q:=large_pow163 N (by omega)
  obtain ⟨hQ27,hQ8⟩:=checkpoint_congruence163 l
  change Q%27=4 at hQ27
  change Q%8=0 at hQ8
  have hS:27*S=5*Q+7:=by dsimp[S];omega
  have hN8:N%8=5:=by dsimp[N];omega
  have hS8:S%8=5:=by omega
  have hSN:N ≤ S:=by omega
  have hH8:H%8=0:=by dsimp[H];omega
  have hHK:H=8*K:=by dsimp[K];omega
  have hHS:H+N=Q+S:=by dsimp[H];omega
  have hHL:l+4 ≤ H:=by omega
  have hK:2 ≤ K:=by omega
  have hGap:maximalGap161 2 N+2=Q:=binary_gap161 N
  have hSub:H-maximalGap161 2 N+N=S+2:=by omega
  have hSmall:4*(S+2) < H:=by omega
  refine ⟨by omega,hK,by omega,hHK,by omega,?_,?_⟩
  · rw[hSub];exact hSmall
  · rw[hSub,hHS,show S+2-2=S by omega]
    exact binary_three_hit163 Q S (by omega) hS

/-- The actual unique deficient endpoint at each of these checkpoints
terminates, uniformly in the parameter. -/
theorem binary_deficit_closed163 (l y:ℕ)
    (hy:y∈terminalGrid 2 2 ((2^(37+72*l+1)+(5*2^(37+72*l+1)+7)/27-(37+72*l))/8))
    (hDef:0 < gridDeficit159 2 2 ((2^(37+72*l+1)+(5*2^(37+72*l+1)+7)/27-(37+72*l))/8) y):
    rumorSeq 2 (8*((2^(37+72*l+1)+(5*2^(37+72*l+1)+7)/27-(37+72*l))/8)) y (37+72*l+3)=0:=by
  let N:=37+72*l
  let Q:=2^(N+1)
  let S:=(5*Q+7)/27
  let H:=Q+S-N
  let K:=H/8
  change y∈terminalGrid 2 2 K at hy
  change 0 < gridDeficit159 2 2 K y at hDef
  change rumorSeq 2 (8*K) y (N+3)=0
  obtain ⟨hN,hK,hLate,hHK,hGap,hSmall,hHit⟩:=binary_checkpoint163 l
  change 2 ≤ K at hK
  change H=8*K at hHK
  change maximalGap161 2 N < H at hGap
  change 4*(H-maximalGap161 2 N+N)<H at hSmall
  change rumorSeq 2 (H+N) (4*(H-maximalGap161 2 N+N-2)) 3=0 at hHit
  have E:=short_deficit_geometric161 2 K y (by decide) hK hy hDef
  change y=2^3*K-maximalGap161 2 2 at E
  have hE:y=H-maximalGap161 2 2:=by norm_num at E;rw[hHK];exact E
  have hStep:=geometric_common161 2 H 2 N 2 (by decide) (by decide) le_rfl (by omega) hGap (by simpa using hSmall)
  norm_num at hStep
  have R:=shifted155 2 H y N 3
  rw[hE,hStep,hHit] at R
  rw[←hE] at R
  rw[←hHK]
  exact R.symm

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

theorem binary_two_hit163 (Q S:ℕ)(hS:0 < S)(hE:13*S=3*Q+4):
    rumorSeq 2 (Q+S) (4*S) 2=0:=by
  let y:=7*S-Q-1
  have hY:7*S=Q+1+y:=by dsimp[y];omega
  have hYlt:y < Q+S+1:=by omega
  have hYeq:2*y=Q+S+2:=by omega
  have hStep:rumorSeq 2 (Q+S) (4*S) 1=y:=by
    simp only[rumorSeq]
    have I:2*(4*S)=(1+(Q+S))+y:=by omega
    rw[I,Nat.add_mod,Nat.mod_self,zero_add,Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  change (2*rumorSeq 2 (Q+S) (4*S) 1)%(2+(Q+S))=0
  rw[hStep,hYeq,show 2+(Q+S)=Q+S+2 by omega,Nat.mod_self]

private def oddH163 (l:ℕ):ℕ:=
  2^(15+12*l+1)+(3*2^(15+12*l+1)+4)/13-(15+12*l)

/-- A second cofinal family, now on the odd geometric layers used by
the prime full-fiber reduction. Its unique exceptional endpoint
returns to zero with the fixed final quotient digits 1,1. -/
theorem binary_odd_closed163 (l:ℕ):
    l+4 ≤ oddH163 l ∧ 6 < oddH163 l ∧ oddH163 l%2=1 ∧
    rumorSeq 2 (oddH163 l) (oddH163 l-6) (15+12*l+2)=0:=by
  let N:=15+12*l
  let Q:=2^(N+1)
  let S:=(3*Q+4)/13
  let H:=Q+S-N
  change l+4 ≤ H ∧ 6 < H ∧ H%2=1 ∧ rumorSeq 2 H (H-6) (N+2)=0
  have hN:15 ≤ N:=by dsimp[N];omega
  have hL:l+15 ≤ N:=by dsimp[N];omega
  have hQ:32*(N+1) < Q:=large_pow163 N (by omega)
  have A:(2:ℕ)^16≡3 [MOD 13]:=by decide
  have B:(2:ℕ)^12≡1 [MOD 13]:=by decide
  have D:=A.mul (B.pow l)
  rw[←pow_mul,←pow_add,one_pow,mul_one] at D
  have hQ13:Q%13=3:=by dsimp[Q,N];rw[show 15+12*l+1=16+12*l by omega];exact D
  have hQ2:Q%2=0:=by
    dsimp[Q]
    rw[pow_succ',Nat.mul_mod]
    simp
  have hS:13*S=3*Q+4:=by dsimp[S];omega
  have hN2:N%2=1:=by dsimp[N];omega
  have hS2:S%2=0:=by omega
  have hSN:N ≤ S:=by omega
  have hHS:H+N=Q+S:=by dsimp[H];omega
  have hH2:H%2=1:=by dsimp[H];omega
  have hG:maximalGap161 2 N+2=Q:=binary_gap161 N
  have hGlt:maximalGap161 2 N < H:=by omega
  have hSub:H-maximalGap161 2 N+N=S+2:=by omega
  have hSmall:2^2*(H-maximalGap161 2 N+N)<H:=by rw[hSub];norm_num;omega
  have hStep:=geometric_common161 2 H 2 N 2 (by decide) (by decide) le_rfl (by omega) hGlt hSmall
  have h6:maximalGap161 2 2=6:=by decide
  rw[h6,hSub,show S+2-2=S by omega,pow_two] at hStep
  have hStep':rumorSeq 2 H (H-6) N=4*S:=by simpa using hStep
  have hHit:=binary_two_hit163 Q S (by omega) hS
  have E:=shifted155 2 H (H-6) N 2
  rw[hStep',hHS,hHit] at E
  exact ⟨by omega,by omega,hH2,E.symm⟩

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

theorem ternary_two_hit163 (Q S:ℕ)(hS:0 < S)(hE:235*S=8*Q+10):
    rumorSeq 3 (Q+S) (27*S) 2=0:=by
  let y:=79*S-2*Q-2
  have hY:79*S=2*Q+2+y:=by dsimp[y];omega
  have hYlt:y < Q+S+1:=by omega
  have hYeq:3*y=2*(Q+S+2):=by omega
  have hStep:rumorSeq 3 (Q+S) (27*S) 1=y:=by
    simp only[rumorSeq]
    have I:3*(27*S)=2*(1+(Q+S))+y:=by omega
    rw[I,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  change (3*rumorSeq 3 (Q+S) (27*S) 1)%(2+(Q+S))=0
  rw[hStep,hYeq,show 2+(Q+S)=Q+S+2 by omega,Nat.mul_mod_left]

private theorem ternary_gap163 (N:ℕ):2*(maximalGap161 3 N+3)=3^(N+1)+3:=by
  induction N with
  | zero=>decide
  | succ N ih=>
    rw[maximalGap161,show N+1+1=N+1+1 by rfl,pow_succ]
    omega

private theorem ternary_gap_mod163 (N:ℕ)(hN:3 ≤ N):maximalGap161 3 N%81=39:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hN
  induction j with
  | zero=>decide
  | succ j ih=>
    rw[show 3+(j+1)=(3+j)+1 by omega,maximalGap161]
    omega

private theorem ternary_large163 (N:ℕ)(hN:8 ≤ N):128*(N+1) < 3^N:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hN
  induction j with
  | zero=>decide
  | succ j ih=>
    rw[show 8+(j+1)=(8+j)+1 by omega,pow_succ]
    omega

private def ternaryH163 (N:ℕ):ℕ:=
  let Q:=maximalGap161 3 N+3
  Q+(8*Q+10)/235-N

set_option maxHeartbeats 600000 in
private theorem ternary_finish163 (N G Q S:ℕ)
    (hN:110 ≤ N)(hG:G=maximalGap161 3 N)(hQG:Q=G+3)
    (hQ:128*(N+1)<Q)(hS:235*S=8*Q+10)(hQ81:Q%81=42)(hS81:S%81=58):
    let H:=Q+S-N
    N < H ∧ 39 < H ∧ (N%3=2→H%3=2) ∧ (N%81=19→H%81=0) ∧
    rumorSeq 3 H (H-39) (N+2)=0:=by
  let H:=Q+S-N
  change N < H ∧ 39 < H ∧ (N%3=2→H%3=2) ∧ (N%81=19→H%81=0) ∧
    rumorSeq 3 H (H-39) (N+2)=0
  have hSN:N ≤ S:=by clear hQ81 hS81 hG;omega
  have hHS:H+N=Q+S:=by
    change Q+S-N+N=Q+S
    exact Nat.sub_add_cancel (by clear hQ81 hS81 hG;omega)
  have hGlt:G < H:=by clear hQ81 hS81 hG;omega
  have hSub:H-G+N=S+3:=by clear hQ81 hS81 hG;omega
  have hSmall:3^3*(H-G+N)<H:=by rw[hSub];norm_num;clear hQ81 hS81 hG;omega
  have hStep:=geometric_common161 3 H 3 N 3 (by decide) (by decide) le_rfl (by omega)
    (by rw[←hG];exact hGlt) (by rw[←hG];exact hSmall)
  have h39:maximalGap161 3 3=39:=by decide
  rw[h39,←hG,hSub,show S+3-3=S by omega] at hStep
  have hStep':rumorSeq 3 H (H-39) N=27*S:=by simpa using hStep
  have hHit:=ternary_two_hit163 Q S (by omega) hS
  have E:=shifted155 3 H (H-39) N 2
  rw[hStep',hHS,hHit] at E
  refine ⟨by clear hQ81 hS81 hG;omega,by clear hQ81 hS81 hG;omega,?_,?_,E.symm⟩
  · intro hn
    have a:Q%3=0:=by omega
    have b:S%3=1:=by omega
    change (Q+S-N)%3=2
    omega
  · intro hn
    change (Q+S-N)%81=0
    omega

/- All members of the arithmetic family N=18+92j, j≥1,
have an explicit terminal itinerary for the unique geometric
exceptional state. The modulus can later be aligned in several ways. -/
private theorem ternary_s_mod163 (Q S:ℕ)(hQ:Q%81=42)(hS:235*S=8*Q+10):S%81=58:=by
  omega

private theorem ternary_return_of_eq163 (N j:ℕ)(he:N=18+92*j)(hj:1 ≤ j):
    let H:=ternaryH163 N
    N < H ∧ 39 < H ∧ (N%3=2→H%3=2) ∧ (N%81=19→H%81=0) ∧
    rumorSeq 3 H (H-39) (N+2)=0:=by
  let G:=maximalGap161 3 N
  let Q:=G+3
  let S:=(8*Q+10)/235
  let H:=Q+S-N
  change N < H ∧ 39 < H ∧ (N%3=2→H%3=2) ∧ (N%81=19→H%81=0) ∧
    rumorSeq 3 H (H-39) (N+2)=0
  have hN:110 ≤ N:=by omega
  have hQ:128*(N+1) < Q:=by
    have I:=ternary_large163 N (by omega)
    have J:=maxgap_pow_lower161 3 N (by decide) (by omega)
    change 3^N ≤ G at J
    change 128*(N+1) < G+3
    omega
  have hQeq:2*Q=3^(N+1)+3:=ternary_gap163 N
  have A:(3:ℕ)^19≡112 [MOD 235]:=by decide
  have B:(3:ℕ)^92≡1 [MOD 235]:=by decide
  have D:=A.mul (B.pow j)
  rw[←pow_mul,←pow_add,one_pow,mul_one] at D
  have hP:3^(N+1)%235=112:=by rw[show N+1=19+92*j by omega];exact D
  have hS:235*S=8*Q+10:=by
    change 235*((8*Q+10)/235)=8*Q+10
    omega
  have hQ81:Q%81=42:=by
    have I:=ternary_gap_mod163 N (by omega)
    change G%81=39 at I
    change (G+3)%81=42
    rw[Nat.add_mod G 3 81,I]
  have hS81:S%81=58:=ternary_s_mod163 Q S hQ81 hS
  exact ternary_finish163 N G Q S hN rfl rfl hQ hS hQ81 hS81

theorem ternary_return163 (j:ℕ)(hj:1 ≤ j):
    let N:=18+92*j
    let H:=ternaryH163 N
    N < H ∧ 39 < H ∧ (N%3=2→H%3=2) ∧ (N%81=19→H%81=0) ∧
    rumorSeq 3 H (H-39) (N+2)=0:=
  ternary_return_of_eq163 (18+92*j) j rfl hj

/-- A cofinal ternary prime geometric family, aligned at H≡2 mod3. -/
theorem ternary_odd_closed163 (l:ℕ):
    let N:=110+276*l
    let H:=ternaryH163 N
    l+6 ≤ H ∧ 39 < H ∧ H%3=2 ∧ rumorSeq 3 H (H-39) (N+2)=0:=by
  let N:=110+276*l
  let H:=ternaryH163 N
  change l+6 ≤ H ∧ 39 < H ∧ H%3=2 ∧ rumorSeq 3 H (H-39) (N+2)=0
  have R:=ternary_return163 (1+3*l) (by omega)
  rw[show 18+92*(1+3*l)=N by dsimp[N];omega] at R
  change N < H ∧ 39 < H ∧ (N%3=2→H%3=2) ∧ _ ∧ _ at R
  exact ⟨by dsimp[N] at *;omega,R.2.1,R.2.2.1 (by dsimp[N];omega),R.2.2.2.2⟩

/-- A cofinal shortest aligned ternary grid, aligned modulo 81. -/
theorem ternary_grid_closed163 (l:ℕ):
    let N:=5446+7452*l
    let H:=ternaryH163 N
    let K:=H/81
    3 ≤ K ∧ l+6 ≤ 81*K ∧ H=81*K ∧ rumorSeq 3 H (H-39) (N+2)=0:=by
  let N:=5446+7452*l
  let H:=ternaryH163 N
  let K:=H/81
  change 3 ≤ K ∧ l+6 ≤ 81*K ∧ H=81*K ∧ rumorSeq 3 H (H-39) (N+2)=0
  have R:=ternary_return163 (59+81*l) (by omega)
  rw[show 18+92*(59+81*l)=N by dsimp[N];omega] at R
  change N < H ∧ 39 < H ∧ (N%3=2→H%3=2) ∧ (N%81=19→H%81=0) ∧ _ at R
  have hH8:=R.2.2.2.1 (by dsimp[N];omega)
  have hHK:H=81*K:=by dsimp[K];omega
  refine ⟨?_,?_,hHK,R.2.2.2.2⟩
  · dsimp[N] at *;omega
  · dsimp[N] at *;omega

theorem ternary_deficit_closed163 (l y:ℕ)
    (hy:y∈terminalGrid 3 3 (ternaryH163 (5446+7452*l)/81))
    (hDef:0 < gridDeficit159 3 3 (ternaryH163 (5446+7452*l)/81) y):
    rumorSeq 3 (81*(ternaryH163 (5446+7452*l)/81)) y (5446+7452*l+2)=0:=by
  let N:=5446+7452*l
  let H:=ternaryH163 N
  let K:=H/81
  change y∈terminalGrid 3 3 K at hy
  change 0 < gridDeficit159 3 3 K y at hDef
  change rumorSeq 3 (81*K) y (N+2)=0
  obtain ⟨hK,hLate,hHK,hHit⟩:=ternary_grid_closed163 l
  change 3 ≤ K at hK
  change H=81*K at hHK
  change rumorSeq 3 H (H-39) (N+2)=0 at hHit
  have E:=short_deficit_geometric161 3 K y (by decide) hK hy hDef
  have h39:maximalGap161 3 3=39:=by decide
  change y=3^4*K-maximalGap161 3 3 at E
  rw[h39] at E
  norm_num at E
  rw[←hHK] at E
  rw[←hHK,E]
  exact hHit

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- Any two quotient digits give an exact terminal orbit when the
linear seed identity holds. The proof uses no eventual termination. -/
theorem two_hit165 (b M x d e:ℕ)(hb:1 < b)(hM:b < M)(he:e < b)
    (hE:b*(b*x)=b*(d*(M+1))+e*(M+2)):
    rumorSeq b M x 2=0:=by
  have hD:d*(M+1) ≤ b*x:=by
    have I:b*(d*(M+1)) ≤ b*(b*x):=by omega
    exact Nat.le_of_mul_le_mul_left I (by omega)
  let y:=b*x-d*(M+1)
  have hy:b*x=d*(M+1)+y:=by dsimp[y];omega
  have hY:b*y=e*(M+2):=by
    rw[hy,Nat.mul_add] at hE
    omega
  have hYlt:y < M+1:=by
    by_contra hn
    have I: b*(M+1) ≤ b*y:=Nat.mul_le_mul_left b (by omega)
    have J: e*(M+2) ≤ (b-1)*(M+2):=Nat.mul_le_mul_right _ (by omega)
    have K:(b-1)*(M+2) < b*(M+1):=by
      have E:b-1+1=b:=by omega
      nlinarith
    omega
  have hStep:rumorSeq b M x 1=y:=by
    change (b*x)%(1+M)=y
    rw[hy,show 1+M=M+1 by omega,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod]
    exact Nat.mod_eq_of_lt hYlt
  change (b*rumorSeq b M x 1)%(2+M)=0
  rw[hStep,hY,show 2+M=M+2 by omega,Nat.mul_mod_left]

/-- For an admissible initial state, the two-digit criterion is exact
in both directions. In particular every successful itinerary is
detected by a finite search through the b² pairs of quotient digits. -/
theorem two_hit_iff165 (b M x:ℕ)(hb:1 < b)(hM:b < M)(hx:x < M):
    rumorSeq b M x 2=0 ↔
      ∃ d e:ℕ,d < b ∧ e < b ∧ b*(b*x)=b*(d*(M+1))+e*(M+2):=by
  constructor
  · intro hHit
    let d:=b*x/(M+1)
    let y:=b*x%(M+1)
    let e:=b*y/(M+2)
    have hY:y < M+1:=Nat.mod_lt _ (by omega)
    have hd:d < b:=by
      dsimp[d]
      apply (Nat.div_lt_iff_lt_mul (by omega)).2
      nlinarith
    have he:e < b:=by
      dsimp[e]
      apply (Nat.div_lt_iff_lt_mul (by omega)).2
      nlinarith
    have hStep:rumorSeq b M x 1=y:=by
      change (b*x)%(1+M)=y
      rw[show 1+M=M+1 by omega]
    have hZero:b*y%(M+2)=0:=by
      change (b*rumorSeq b M x 1)%(2+M)=0 at hHit
      rwa[hStep,show 2+M=M+2 by omega] at hHit
    have hD:b*x=d*(M+1)+y:=by
      have E:=Nat.mod_add_div (b*x) (M+1)
      change y+(M+1)*d=b*x at E
      linarith only [E,show (M+1)*d=d*(M+1) by ring]
    have hE:b*y=e*(M+2):=by
      have E:=Nat.mod_add_div (b*y) (M+2)
      rw[hZero,zero_add] at E
      change (M+2)*e=b*y at E
      rw[←E,Nat.mul_comm]
    refine ⟨d,e,hd,he,?_⟩
    calc
      b*(b*x)=b*(d*(M+1))+b*y:=by rw[hD,Nat.mul_add]
      _=b*(d*(M+1))+e*(M+2):=by rw[hE]
  · rintro ⟨d,e,hd,he,hE⟩
    exact two_hit165 b M x d e hb hM he hE

theorem gap_identity165 (b N:ℕ)(hb:1 < b):
    (b-1)*(maximalGap161 b N+b)=b^(N+1)+b*(b-2):=by
  induction N with
  | zero =>
    simp only[maximalGap161,zero_add,zero_add,pow_one]
    have I:b-1+1=b:=by omega
    have J:b-2+2=b:=by omega
    nlinarith
  | succ N ih =>
    rw[maximalGap161,pow_succ]
    have I:b-1+1=b:=by omega
    have J:b-2+2=b:=by omega
    have K:(b-1)*(maximalGap161 b N+b)*b =
        (b-1)*(b*(maximalGap161 b N+1)+b)+(b-1)*b*(b-2):=by
      nlinarith [congrArg (fun t:ℕ=>(b-1)*b*t) J]
    rw[ih] at K
    have L:b*(b-2)*b=(b-1)*b*(b-2)+b*(b-2):=by
      nlinarith [congrArg (fun t:ℕ=>b*(b-2)*t) I]
    nlinarith

private theorem large165 (N:ℕ)(hN:32 ≤ N):10000000*(N+1) < 2^N:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hN
  induction j with
  | zero=>decide
  | succ j ih=>
    rw[show 32+(j+1)=32+j+1 by omega,pow_succ]
    omega

private theorem large_gap165 (b N:ℕ)(hb:2 ≤ b)(hN:32 ≤ N):
    10000000*(N+1) < maximalGap161 b N+b:=by
  have A:=large165 N hN
  have B:2^N ≤ b^N:=Nat.pow_le_pow_left hb N
  have C:=maxgap_pow_lower161 b N (by omega) (by omega)
  omega

private theorem pow_period165 (b N T l m r f:ℕ)
    (hN:N+1 < 2^f)(hT:T < 2^f)
    (hR:ExactMod165.powmod b (N+1) m f=r)
    (hP:ExactMod165.powmod b T m f=1%m):
    b^(N+T*l+1)%m=r:=by
  have A:b^(N+1)%m=r:=(ExactMod165.powmod_eq b (N+1) m f hN).symm.trans hR
  have B:b^T≡1 [MOD m]:=(ExactMod165.powmod_eq b T m f hT).symm.trans hP
  have C:=B.pow l
  rw[←pow_mul,one_pow] at C
  have D: b^(N+1)≡r [MOD m]:=by
    unfold Nat.ModEq
    rw[A,←A,Nat.mod_mod,A]
  have E:=D.mul C
  rw[←pow_add,mul_one,show N+1+T*l=N+T*l+1 by omega] at E
  have hr:r%m=r:=by rw[←A,Nat.mod_mod]
  change b^(N+T*l+1)%m=r%m at E
  rwa[hr] at E

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private theorem return165 (b H N G Q S:ℕ)(hb:1 < b)(hN:b ≤ N)
    (hG:G=maximalGap161 b N)(hQ:Q=G+b)(hH:H=Q+S-N)
    (hSN:N < S+b)(hHS:H+N=Q+S)(hSmall:b^b*(S+b) < H)
    (hHit:rumorSeq b (Q+S) (b^b*S) 2=0):
    G < H ∧ b^b*(H-G+N) < H ∧
    rumorSeq b H (H-maximalGap161 b b) (N+2)=0:=by
  have hGlt:G < H:=by omega
  have hSub:H-G+N=S+b:=by omega
  have hSmall':b^b*(H-G+N) < H:=by rwa[hSub]
  have hStep:=geometric_common161 b H b N b hb (by omega) le_rfl hN
    (by rw[←hG];exact hGlt) (by rw[←hG];exact hSmall')
  rw[←hG,hSub,show S+b-b=S by omega] at hStep
  have E:=shifted155 b H (H-maximalGap161 b b) N 2
  rw[hStep,hHS,hHit] at E
  exact ⟨hGlt,hSmall',E.symm⟩

private theorem alignFiveOdd165 (H N Q S:ℕ)(he:H+N=Q+S)
    (hQ:Q%5=0)(hS:S%5=3)(hN:N%5=4):H%5=4:=by omega

private theorem alignSevenOdd165 (H N Q S:ℕ)(he:H+N=Q+S)
    (hQ:Q%7=0)(hS:S%7=5)(hN:N%7=6):H%7=6:=by omega

private theorem alignSevenGrid165 (H N Q S:ℕ)(he:H+N=Q+S)
    (hQ:Q%5764801=960806)(hS:S%5764801=3755848)(hN:N%5764801=4716654):
    H%5764801=0:=by omega

private theorem alignFiveGrid165 (H N Q S:ℕ)(he:H+N=Q+S)
    (hQ:Q%15625=3910)(hS:S%15625=553)(hN:N%15625=4463):
    H%15625=0:=by omega

private theorem five_s_mod165 (Q S:ℕ)(hQ:Q%5=0)(hS:78107*S=18*Q+21):S%5=3:=by
  have E:78107*S≡1 [MOD 5]:=by
    rw[hS]
    have A:Q≡0 [MOD 5]:=hQ
    exact ((Nat.ModEq.refl 18).mul A).add (Nat.ModEq.refl 21)
  have I:3*78107≡1 [MOD 5]:=by decide
  have J:3*(78107*S)≡3*1 [MOD 5]:=(Nat.ModEq.refl 3).mul E
  rw[←Nat.mul_assoc] at J
  have K:=I.mul (Nat.ModEq.refl S)
  rw[one_mul] at K
  exact K.symm.trans J

private def fiveH165 (N:ℕ):ℕ:=
  let Q:=maximalGap161 5 N+5
  Q+(18*Q+21)/78107-N

private def sevenH165 (N:ℕ):ℕ:=
  let Q:=maximalGap161 7 N+7
  Q+(11*Q+15)/40353596-N

set_option maxHeartbeats 1000000 in
private theorem five_finish165 (N G Q S:ℕ)
    (hN:32 ≤ N)(hG:G=maximalGap161 5 N)(hQG:Q=G+5)
    (hQ:10000000*(N+1) < Q)(hS:78107*S=18*Q+21)
    (hQ5:Q%5=0):
    let H:=Q+S-N
    N < H ∧ 3905 < H ∧ (N%5=4→H%5=4) ∧
    rumorSeq 5 H (H-3905) (N+2)=0:=by
  let H:=Q+S-N
  change N < H ∧ 3905 < H ∧ (N%5=4→H%5=4) ∧ rumorSeq 5 H (H-3905) (N+2)=0
  have hSN:N < S+5:=by linarith only [hQ,hS]
  have hNQ:N ≤ Q:=by linarith only [hQ]
  have hHS:H+N=Q+S:=by dsimp[H];exact Nat.sub_add_cancel (hNQ.trans (Nat.le_add_right Q S))
  have hSmall:5^5*(S+5) < H:=by
    have I:3125*(S+5)+N < Q+S:=by linarith only [hQ,hS]
    rw[show 5^5=3125 by decide]
    linarith only [I,hHS]
  have hHit:rumorSeq 5 (Q+S) (5^5*S) 2=0:=by
    apply two_hit165 5 (Q+S) (5^5*S) 3 3 (by decide) (by linarith only [hQ]) (by decide)
    norm_num
    linarith only [hS]
  have R:=return165 5 H N G Q S (by decide) ((by decide : 5≤32).trans hN) hG hQG rfl hSN hHS hSmall hHit
  have hGap:maximalGap161 5 5=3905:=by decide
  rw[hGap] at R
  have hHt:2*N < Q+S:=by linarith only [hQ]
  have hBig:3905+N<Q+S:=by linarith only [hQ]
  refine ⟨by linarith only [hHt,hHS],by linarith only [hBig,hHS],?_,R.2.2⟩
  exact fun hn=>alignFiveOdd165 H N Q S hHS hQ5 (five_s_mod165 Q S hQ5 hS) hn

private theorem five_seed165 (p Q:ℕ)(he:4*Q=p+15)(hp:p%312428=260337):
    78107*((18*Q+21)/78107)=18*Q+21:=by
  have E:p=312428*(p/312428)+260337:=by omega
  have F:Q=78107*(p/312428)+65088:=by omega
  rw[F]
  have I:18*(78107*(p/312428)+65088)+21=78107*(18*(p/312428)+15):=by omega
  rw[I,Nat.mul_div_cancel_left _ (by decide : 0<78107)]

private theorem five_return165 (N:ℕ)(hN:32 ≤ N)
    (hP:5^(N+1)%312428=260337):
    N < fiveH165 N ∧ 3905 < fiveH165 N ∧ (N%5=4→fiveH165 N%5=4) ∧
    rumorSeq 5 (fiveH165 N) (fiveH165 N-3905) (N+2)=0:=by
  let G:=maximalGap161 5 N
  let Q:=G+5
  let S:=(18*Q+21)/78107
  have hQ:10000000*(N+1) < Q:=large_gap165 5 N (by decide) hN
  have hEq:4*Q=5^(N+1)+15:=by
    have I:=gap_identity165 5 N (by decide)
    exact I
  have hS:78107*S=18*Q+21:=by
    exact five_seed165 (5^(N+1)) Q hEq hP
  have hQ5:Q%5=0:=by
    change (maximalGap161 5 N+5)%5=0
    cases N with
    | zero=>decide
    | succ n=>simp [maximalGap161,Nat.add_mod]
  exact five_finish165 N G Q S hN rfl rfl hQ hS hQ5

theorem five_prime165 (l:ℕ):
    let N:=28044+37980*l
    let H:=fiveH165 N
    l+10 ≤ H ∧ 3905 < H ∧ H%5=4 ∧ rumorSeq 5 H (H-3905) (N+2)=0:=by
  let N:=28044+37980*l
  let H:=fiveH165 N
  have P:5^(N+1)%312428=260337:=pow_period165 5 28044 37980 l 312428 260337 16
    (by decide) (by decide) (by decide) (by decide)
  have R:=five_return165 N (by dsimp[N];omega) P
  change N < H ∧ 3905 < H ∧ (N%5=4→H%5=4) ∧ _ at R
  have hL:l+10≤N:=by dsimp[N];omega
  exact ⟨hL.trans (Nat.le_of_lt R.1),R.2.1,R.2.2.1 (by dsimp[N];omega),R.2.2.2⟩

set_option maxHeartbeats 1000000 in
private theorem seven_finish165 (N G Q S:ℕ)
    (hN:32 ≤ N)(hG:G=maximalGap161 7 N)(hQG:Q=G+7)
    (hQ:10000000*(N+1) < Q)(hS:40353596*S=11*Q+15)
    (hQ7:Q%5764801=960806):
    let H:=Q+S-N
    N < H ∧ 960799 < H ∧ (N%7=6→H%7=6) ∧
    (N%5764801=4716654→H%5764801=0) ∧
    G < H ∧ 7^7*(H-G+N) < H ∧
    rumorSeq 7 H (H-960799) (N+2)=0 ∧ rumorSeq 7 (Q+S) (7^7*S) 2=0:=by
  let H:=Q+S-N
  have hSN:N < S+7:=by linarith only [hQ,hS]
  have hNQ:N ≤ Q:=by linarith only [hQ]
  have hHS:H+N=Q+S:=by dsimp[H];exact Nat.sub_add_cancel (hNQ.trans (Nat.le_add_right Q S))
  have hSmall:7^7*(S+7) < H:=by
    have I:823543*(S+7)+N < Q+S:=by linarith only [hQ,hS]
    rw[show 7^7=823543 by decide]
    linarith only [I,hHS]
  have hHit:rumorSeq 7 (Q+S) (7^7*S) 2=0:=by
    apply two_hit165 7 (Q+S) (7^7*S) 1 4 (by decide) (by linarith only [hQ]) (by decide)
    norm_num
    linarith only [hS]
  have R:=return165 7 H N G Q S (by decide) ((by decide : 7≤32).trans hN) hG hQG rfl hSN hHS hSmall hHit
  have hGap:maximalGap161 7 7=960799:=by decide
  rw[hGap] at R
  have hS7:S%5764801=3755848:=by
    have A: Q≡960806 [MOD 5764801]:=by exact hQ7
    have B:40353596*S≡11*960806+15 [MOD 5764801]:=by
      rw[hS]
      exact ((Nat.ModEq.refl 11).mul A).add (Nat.ModEq.refl 15)
    have C:2620364*40353596≡1 [MOD 5764801]:=by decide
    have D:=((Nat.ModEq.refl 2620364).mul B)
    rw[←Nat.mul_assoc] at D
    have E:=C.mul (Nat.ModEq.refl S)
    rw[one_mul] at E
    have F:=E.symm.trans D
    exact F
  have hHt:2*N < Q+S:=by linarith only [hQ]
  have hBig:960799+N<Q+S:=by linarith only [hQ]
  refine ⟨by linarith only [hHt,hHS],by linarith only [hBig,hHS],?_,?_,R.1,R.2.1,R.2.2,hHit⟩
  · intro hn
    have AQ:Q%7=0:=by
      rw[←Nat.mod_mod_of_dvd Q (by decide : 7∣5764801),hQ7]
    have AS:S%7=5:=by
      rw[←Nat.mod_mod_of_dvd S (by decide : 7∣5764801),hS7]
    exact alignSevenOdd165 H N Q S hHS AQ AS hn
  · exact fun hn=>alignSevenGrid165 H N Q S hHS hQ7 hS7 hn

private theorem seven_gap_mod165 (N:ℕ)(hN:7 ≤ N):maximalGap161 7 N%5764801=960799:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hN
  induction j with
  | zero=>decide
  | succ j ih=>
    rw[show 7+(j+1)=(7+j)+1 by omega,maximalGap161]
    omega

private theorem seven_seed165 (p Q:ℕ)(he:6*Q=p+35)(hp:p%242121576=132066271):
    40353596*((11*Q+15)/40353596)=11*Q+15:=by
  have E:p=242121576*(p/242121576)+132066271:=by omega
  have F:Q=40353596*(p/242121576)+22011051:=by omega
  rw[F]
  have I:11*(40353596*(p/242121576)+22011051)+15=40353596*(11*(p/242121576)+6):=by omega
  rw[I,Nat.mul_div_cancel_left _ (by decide : 0<40353596)]

private theorem seven_return165 (N:ℕ)(hN:32 ≤ N)
    (hP:7^(N+1)%242121576=132066271):
    let G:=maximalGap161 7 N
    let Q:=G+7
    let S:=(11*Q+15)/40353596
    let H:=sevenH165 N
    N < H ∧ 960799 < H ∧ (N%7=6→H%7=6) ∧
    (N%5764801=4716654→H%5764801=0) ∧
    G < H ∧ 7^7*(H-G+N) < H ∧
    rumorSeq 7 H (H-960799) (N+2)=0 ∧ rumorSeq 7 (Q+S) (7^7*S) 2=0:=by
  let G:=maximalGap161 7 N
  let Q:=G+7
  let S:=(11*Q+15)/40353596
  have hQ:10000000*(N+1) < Q:=large_gap165 7 N (by decide) hN
  have hEq:6*Q=7^(N+1)+35:=gap_identity165 7 N (by decide)
  have hS:40353596*S=11*Q+15:=by
    exact seven_seed165 (7^(N+1)) Q hEq hP
  have hQ7:Q%5764801=960806:=by
    have I:=seven_gap_mod165 N (by omega)
    change G%5764801=960799 at I
    change (G+7)%5764801=960806
    rw[Nat.add_mod G 7 5764801,I]
  exact seven_finish165 N G Q S hN rfl rfl hQ hS hQ7

theorem seven_prime165 (l:ℕ):
    let N:=66246718+70618786*l
    let H:=sevenH165 N
    l+14 ≤ H ∧ 960799 < H ∧ H%7=6 ∧ rumorSeq 7 H (H-960799) (N+2)=0:=by
  let N:=66246718+70618786*l
  let H:=sevenH165 N
  have P:7^(N+1)%242121576=132066271:=pow_period165 7 66246718 70618786 l 242121576 132066271 27
    (by decide) (by decide) (by decide) (by decide)
  have R:=seven_return165 N (by dsimp[N];omega) P
  change N < H ∧ 960799 < H ∧ (N%7=6→H%7=6) ∧ _ at R
  have hL:l+14≤N:=by dsimp[N];omega
  exact ⟨hL.trans (Nat.le_of_lt R.1),R.2.1,R.2.2.1 (by dsimp[N];omega),R.2.2.2.2.2.2.1⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem seven_grid165 (l:ℕ):
    let N:=45338285256528+58157606878798*l
    let H:=sevenH165 N
    let K:=H/5764801
    7 ≤ K ∧ l+14 ≤ 5764801*K ∧ H=5764801*K ∧
    rumorSeq 7 H (H-960799) (N+2)=0:=by
  let N:=45338285256528+58157606878798*l
  let H:=sevenH165 N
  let K:=H/5764801
  have P:7^(N+1)%242121576=132066271:=pow_period165 7 45338285256528 58157606878798 l 242121576 132066271 48
    (by decide) (by decide) (by decide) (by decide)
  have R:=seven_return165 N (by dsimp[N];omega) P
  change N < H ∧ 960799 < H ∧ (N%7=6→H%7=6) ∧ (N%5764801=4716654→H%5764801=0) ∧ _ at R
  have I:=R.2.2.2.1 (by dsimp[N];omega)
  have E:H=5764801*K:=by dsimp[K];omega
  refine ⟨?_,?_,E,R.2.2.2.2.2.2.1⟩
  · change 7≤K
    have C:5764801*7≤N:=by dsimp[N];omega
    have D:=C.trans (Nat.le_of_lt R.1)
    rw[E] at D
    exact Nat.le_of_mul_le_mul_left D (by decide)
  · have C:l+14≤N:=by dsimp[N];omega
    rw[←E]
    exact C.trans (Nat.le_of_lt R.1)

theorem seven_deficit165 (l y:ℕ)
    (hy:y∈terminalGrid 7 7 (sevenH165 (45338285256528+58157606878798*l)/5764801))
    (hDef:0 < gridDeficit159 7 7 (sevenH165 (45338285256528+58157606878798*l)/5764801) y):
    rumorSeq 7 (5764801*(sevenH165 (45338285256528+58157606878798*l)/5764801)) y
      (45338285256528+58157606878798*l+2)=0:=by
  let N:=45338285256528+58157606878798*l
  let H:=sevenH165 N
  let K:=H/5764801
  change y∈terminalGrid 7 7 K at hy
  change 0 < gridDeficit159 7 7 K y at hDef
  change rumorSeq 7 (5764801*K) y (N+2)=0
  obtain ⟨hK,hLate,hHK,hHit⟩:=seven_grid165 l
  change 7 ≤ K at hK
  change H=5764801*K at hHK
  change rumorSeq 7 H (H-960799) (N+2)=0 at hHit
  have E:=short_deficit_geometric161 7 K y (by decide) hK hy hDef
  have hGap:maximalGap161 7 7=960799:=by decide
  rw[hGap] at E
  norm_num at E
  rw[←hHK] at E
  rw[←hHK,E]
  exact hHit
end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)
private def fiveGridH165 (N:ℕ):ℕ:=
  let Q:=maximalGap161 5 N+5
  Q+(7*Q+9)/78118-N

set_option maxHeartbeats 1000000 in
private theorem five_grid_finish165 (N G Q S:ℕ)
    (hN:32 ≤ N)(hG:G=maximalGap161 5 N)(hQG:Q=G+5)
    (hQ:10000000*(N+1) < Q)(hS:78118*S=7*Q+9)
    (hQ5:Q%15625=3910)(hN5:N%15625=4463):
    let H:=Q+S-N
    N < H ∧ H%15625=0 ∧ rumorSeq 5 H (H-3905) (N+2)=0:=by
  let H:=Q+S-N
  have hSN:N < S+5:=by linarith only [hQ,hS,Nat.zero_le N]
  have hNQ:N ≤ Q:=by linarith only [hQ,Nat.zero_le N]
  have hHS:H+N=Q+S:=by dsimp[H];exact Nat.sub_add_cancel (hNQ.trans (Nat.le_add_right Q S))
  have hSmall:5^5*(S+5) < H:=by
    have I:3125*(S+5)+N < Q+S:=by linarith only [hQ,hS,Nat.zero_le N]
    rw[show 5^5=3125 by decide]
    linarith only [I,hHS]
  have hHit:rumorSeq 5 (Q+S) (5^5*S) 2=0:=by
    apply two_hit165 5 (Q+S) (5^5*S) 1 2 (by decide) (by linarith only [hQ,Nat.zero_le N,Nat.zero_le S]) (by decide)
    norm_num
    linarith only [hS]
  have R:=return165 5 H N G Q S (by decide) ((by decide : 5≤32).trans hN) hG hQG rfl hSN hHS hSmall hHit
  have hGap:maximalGap161 5 5=3905:=by decide
  rw[hGap] at R
  have hS5:S%15625=553:=by
    have A: Q≡3910 [MOD 15625]:=by exact hQ5
    have B:78118*S≡7*3910+9 [MOD 15625]:=by
      rw[hS]
      exact ((Nat.ModEq.refl 7).mul A).add (Nat.ModEq.refl 9)
    have C:2232*78118≡1 [MOD 15625]:=by decide
    have D:=((Nat.ModEq.refl 2232).mul B)
    rw[←Nat.mul_assoc] at D
    have E:=C.mul (Nat.ModEq.refl S)
    rw[one_mul] at E
    have F:=E.symm.trans D
    exact F
  have hHt:2*N < Q+S:=by linarith only [hQ,Nat.zero_le N,Nat.zero_le S]
  refine ⟨by linarith only [hHt,hHS],?_,R.2.2⟩
  exact alignFiveGrid165 H N Q S hHS hQ5 hS5 hN5

private theorem five_gap_mod165 (N:ℕ)(hN:5 ≤ N):maximalGap161 5 N%15625=3905:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hN
  induction j with
  | zero=>decide
  | succ j ih=>
    rw[show 5+(j+1)=(5+j)+1 by omega,maximalGap161]
    omega

private theorem five_grid_seed165 (p Q:ℕ)(he:4*Q=p+15)(hp:p%312472=267813):
    78118*((7*Q+9)/78118)=7*Q+9:=by
  have E:p=312472*(p/312472)+267813:=by omega
  have F:Q=78118*(p/312472)+66957:=by omega
  rw[F]
  have I:7*(78118*(p/312472)+66957)+9=78118*(7*(p/312472)+6):=by omega
  rw[I,Nat.mul_div_cancel_left _ (by decide : 0<78118)]

private theorem five_grid_return165 (N:ℕ)(hN:32 ≤ N)
    (hN5:N%15625=4463)(hP:5^(N+1)%312472=267813):
    N < fiveGridH165 N ∧ fiveGridH165 N%15625=0 ∧
    rumorSeq 5 (fiveGridH165 N) (fiveGridH165 N-3905) (N+2)=0:=by
  let G:=maximalGap161 5 N
  let Q:=G+5
  let S:=(7*Q+9)/78118
  have hQ:10000000*(N+1) < Q:=large_gap165 5 N (by decide) hN
  have hEq:4*Q=5^(N+1)+15:=gap_identity165 5 N (by decide)
  have hS:78118*S=7*Q+9:=by
    exact five_grid_seed165 (5^(N+1)) Q hEq hP
  have hQ5:Q%15625=3910:=by
    have I:=five_gap_mod165 N (by omega)
    change G%15625=3905 at I
    change (G+5)%15625=3910
    rw[Nat.add_mod G 5 15625,I]
  exact five_grid_finish165 N G Q S hN rfl rfl hQ hS hQ5 hN5

theorem five_grid165 (l:ℕ):
    let N:=15207588+30187500*l
    let H:=fiveGridH165 N
    let K:=H/15625
    5 ≤ K ∧ l+10 ≤ 15625*K ∧ H=15625*K ∧ rumorSeq 5 H (H-3905) (N+2)=0:=by
  let N:=15207588+30187500*l
  let H:=fiveGridH165 N
  let K:=H/15625
  have P:5^(N+1)%312472=267813:=pow_period165 5 15207588 30187500 l 312472 267813 25
    (by decide) (by decide) (by decide) (by decide)
  have R:=five_grid_return165 N (by dsimp[N];omega) (by dsimp[N];omega) P
  change N < H ∧ H%15625=0 ∧ rumorSeq 5 H (H-3905) (N+2)=0 at R
  have E:H=15625*K:=by dsimp[K];omega
  refine ⟨?_,?_,E,R.2.2⟩
  · change 5≤K
    have C:15625*5≤N:=by dsimp[N];omega
    have D:=C.trans (Nat.le_of_lt R.1)
    rw[E] at D
    exact Nat.le_of_mul_le_mul_left D (by decide)
  · have C:l+10≤N:=by dsimp[N];omega
    rw[←E]
    exact C.trans (Nat.le_of_lt R.1)

theorem five_deficit165 (l y:ℕ)
    (hy:y∈terminalGrid 5 5 (fiveGridH165 (15207588+30187500*l)/15625))
    (hDef:0 < gridDeficit159 5 5 (fiveGridH165 (15207588+30187500*l)/15625) y):
    rumorSeq 5 (15625*(fiveGridH165 (15207588+30187500*l)/15625)) y (15207588+30187500*l+2)=0:=by
  let N:=15207588+30187500*l
  let H:=fiveGridH165 N
  let K:=H/15625
  change y∈terminalGrid 5 5 K at hy
  change 0<gridDeficit159 5 5 K y at hDef
  change rumorSeq 5 (15625*K) y (N+2)=0
  obtain ⟨hK,hLate,hHK,hHit⟩:=five_grid165 l
  change 5≤K at hK
  change H=15625*K at hHK
  change rumorSeq 5 H (H-3905) (N+2)=0 at hHit
  have E:=short_deficit_geometric161 5 K y (by decide) hK hy hDef
  have hGap:maximalGap161 5 5=3905:=by decide
  rw[hGap] at E
  norm_num at E
  rw[←hHK] at E
  rw[←hHK,E]
  exact hHit
end PrimeImage155

namespace ExactMod165

theorem residue167 (b n m m' f r:ℕ)(hm:m=m')(hn:n < 2^f)(hr:powmod b n m' f=r):
    b^n%m=r:=
  (congrArg (fun z:ℕ=>b^n%z) hm).trans ((powmod_eq b n m' f hn).symm.trans hr)

theorem period167 (b n m m' f:ℕ)(hm:m=m')(hn:n < 2^f)(hr:powmod b n m' f=1%m'):
    b^n≡1 [MOD m]:=by
  change b^n%m=1%m
  exact (residue167 b n m m' f (1%m') hm hn hr).trans (congrArg (fun z:ℕ=>1%z) hm.symm)

end ExactMod165
namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- A base-uniform two-digit certificate for closing the geometric endpoint.
The two large-layer inequalities are sufficient independently of the
base and of the choice of nonzero quotient word. -/
theorem geometric_digits167 (b N d e S:ℕ)(hb:1 < b)(hN:b ≤ N)
    (hd:d < b)(he:e < b)(ha:0 < d*b+e)
    (hSeed:(b^b*b^2-(d*b+e))*S=(d*b+e)*(maximalGap161 b N+b)+(d*b+2*e))
    (hLarge:(b^b*b^2-(d*b+e))*(N+1) < maximalGap161 b N+b)
    (hMargin:b^2*(b^b*b+N+2) < maximalGap161 b N+b):
    let Q:=maximalGap161 b N+b
    let H:=Q+S-N
    N < S ∧ maximalGap161 b N < H ∧ b^b*(H-maximalGap161 b N+N) < H ∧
      rumorSeq b H (H-maximalGap161 b b) (N+2)=0:=by
  let B:=b^b
  let Q:=maximalGap161 b N+b
  let a:=d*b+e
  let C:=d*b+2*e
  let D:=B*b^2-a
  let H:=Q+S-N
  change D*S=a*Q+C at hSeed
  change D*(N+1) < Q at hLarge
  change b^2*(B*b+N+2) < Q at hMargin
  have hB:0 < B:=pow_pos (by omega) _
  have haLt:a < b^2:=by
    dsimp[a]
    have I: (d+1)*b ≤ b*b:=Nat.mul_le_mul_right b (by omega)
    nlinarith only [I,he]
  have hC:C ≤ 2*b^2:=by dsimp[C,a] at *;nlinarith only[haLt, Nat.zero_le (d*b)]
  have hDpos:0 < D:=by
    have I:b^2 ≤ B*b^2:=by simpa using Nat.mul_le_mul_right (b^2) (show 1 ≤ B by omega)
    dsimp[D];omega
  have hD:D+a=B*b^2:=by dsimp[D];omega
  have hSN:N < S:=by
    by_contra hn
    have I:D*S ≤ D*(N+1):=Nat.mul_le_mul_left D (by omega)
    have J:Q ≤ a*Q:=by simpa using Nat.mul_le_mul_right Q (show 1 ≤ a by dsimp[a];omega)
    omega
  have hHS:H+N=Q+S:=by dsimp[H];omega
  have hQ:0 < Q:=by dsimp[Q];omega
  have hDiff2:(B-1)*a+B ≤ D:=by
    have I:B*(a+1) ≤ B*b^2:=Nat.mul_le_mul_left B (by omega)
    have J:B-1+1=B:=by omega
    have Jm:=congrArg (fun z:ℕ=>z*a) J
    nlinarith only[I,Jm,hD]
  have hBD:(B-1)*C ≤ B*(2*b^2):=Nat.mul_le_mul (by omega) hC
  have hDK:D*(B*b+N) ≤ (B*b^2)*(B*b+N):=Nat.mul_le_mul_right _ (by omega)
  have hMQ:B*(b^2*(B*b+N+2)) < B*Q:=Nat.mul_lt_mul_of_pos_left hMargin hB
  have hErr:(B-1)*C+D*(B*b+N) < B*Q:=by nlinarith only[hBD,hDK,hMQ]
  have hMul:((B-1)*a+B)*Q ≤ D*Q:=Nat.mul_le_mul_right Q hDiff2
  have hSE: D*((B-1)*S)=(B-1)*(a*Q+C):=by rw[←hSeed];ring
  have hSmall:B*(S+b) < H:=by
    by_contra hn
    have hI:H ≤ B*(S+b):=by omega
    have hII:Q ≤ (B-1)*S+B*b+N:=by
      have J:B-1+1=B:=by omega
      nlinarith only[hI,hHS,J]
    have hIII:D*Q ≤ D*((B-1)*S+B*b+N):=Nat.mul_le_mul_left D hII
    have hR:D*((B-1)*S+B*b+N)=(B-1)*(a*Q+C)+D*(B*b+N):=by
      rw[show (B-1)*S+B*b+N=(B-1)*S+(B*b+N) by ring,Nat.mul_add,hSE]
    rw[hR] at hIII
    nlinarith only[hIII,hMul,hErr]
  have hAff:b*(b*(B*S))=b*(d*(Q+S+1))+e*(Q+S+2):=by
    dsimp[a,C] at hD hSeed
    have I: (D+(d*b+e))*S=(B*b^2)*S:=congrArg (fun x:ℕ=>x*S) hD
    nlinarith only[I,hSeed]
  have hM:b < Q+S:=by dsimp[Q] at *;omega
  have hHit:rumorSeq b (Q+S) (B*S) 2=0:=two_hit165 b (Q+S) (B*S) d e hb hM he hAff
  obtain ⟨hG,hSmall',hReturn⟩:=return165 b H N (maximalGap161 b N) Q S hb hN rfl rfl rfl (by omega) hHS hSmall hHit
  exact ⟨hSN,hG,hSmall',hReturn⟩

end PrimeImage155
namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- The arithmetic seed identity propagates along the whole power period.
In addition, the modulus of the new checkpoint is preserved modulo
any common divisor of the period and b^(N0+1), even when that divisor
is not coprime to the base. -/
theorem geometric_period167 (b d e N0 S0 T l:ℕ)(hb:1 < b)(hT:0 < T)
    (hD:0 < b^b*b^2-(d*b+e))
    (hSeed:(b^b*b^2-(d*b+e))*S0=(d*b+e)*(maximalGap161 b N0+b)+(d*b+2*e))
    (hPeriod:b^T ≡ 1 [MOD (b-1)*(b^b*b^2-(d*b+e))]):
    let N:=N0+T*l
    let D:=b^b*b^2-(d*b+e)
    ∃ S:ℕ,D*S=(d*b+e)*(maximalGap161 b N+b)+(d*b+2*e) ∧
      S0 ≤ S ∧ ∀ P:ℕ,P∣b^(N0+1)→P∣T→
      maximalGap161 b N+b+S+N0 ≡ maximalGap161 b N0+b+S0+N [MOD P]:=by
  let N:=N0+T*l
  let a:=d*b+e
  let D:=b^b*b^2-a
  let Q:=maximalGap161 b N+b
  let Q0:=maximalGap161 b N0+b
  let m:=(b-1)*D
  change 0 < D at hD
  change D*S0=a*Q0+(d*b+2*e) at hSeed
  have hm:0 < m:=Nat.mul_pos (by omega) hD
  have hP:b^(T*l) ≡ 1 [MOD m]:=by
    have E:=hPeriod.pow l
    rw[←pow_mul,one_pow] at E
    exact E
  have hF:∃ v:ℕ,b^(T*l)=1+m*v:=by
    have hPos:1 ≤ b^(T*l):=Nat.one_le_pow _ _ (by omega)
    have I:m∣b^(T*l)-1:=(Nat.modEq_iff_dvd' hPos).mp hP.symm
    obtain ⟨v,hv⟩:=I
    exact ⟨v,by omega⟩
  obtain ⟨v,hv⟩:=hF
  have hPow:b^(N+1)=b^(N0+1)*b^(T*l):=by
    dsimp[N];rw[show N0+T*l+1=N0+1+T*l by omega,pow_add]
  have hId: (b-1)*Q=b^(N+1)+b*(b-2):=gap_identity165 b N hb
  have hId0:(b-1)*Q0=b^(N0+1)+b*(b-2):=gap_identity165 b N0 hb
  have hQ:Q=Q0+D*b^(N0+1)*v:=by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b-1 by omega)
    rw[hId,hPow,hv]
    dsimp[m]
    nlinarith only[hId0]
  let S:=S0+a*b^(N0+1)*v
  have hS:D*S=a*Q+(d*b+2*e):=by
    rw[hQ]
    dsimp[S]
    nlinarith only[hSeed]
  refine ⟨S,hS,by dsimp[S];omega,?_⟩
  intro P hP0 hPT
  have hPQ:Q ≡ Q0 [MOD P]:=by
    rw[hQ]
    obtain ⟨q,hq⟩:=hP0
    rw[hq,show D*(P*q)*v=P*(D*q*v) by ring]
    unfold Nat.ModEq
    rw[Nat.add_mul_mod_self_left]
  have hPS:S ≡ S0 [MOD P]:=by
    dsimp[S]
    obtain ⟨q,hq⟩:=hP0
    rw[hq,show a*(P*q)*v=P*(a*q*v) by ring]
    unfold Nat.ModEq
    rw[Nat.add_mul_mod_self_left]
  have hPN:N ≡ N0 [MOD P]:=by
    dsimp[N]
    obtain ⟨q,hq⟩:=hPT
    rw[hq,show P*q*l=P*(q*l) by ring]
    unfold Nat.ModEq
    rw[Nat.add_mul_mod_self_left]
  change Q+S+N0 ≡ Q0+S0+N [MOD P]
  exact (hPQ.add hPS).add hPN.symm

end PrimeImage155
namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private theorem growth167 (b C n:ℕ)(hb:1 < b)(hn:2*(C+5) ≤ n):C*(n+1) < b^n:=by
  let t:=C+5
  obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le hn
  change n=2*t+j at hj
  subst n
  have hP:4*t < b^t:=by
    have E:=pow_gt_linear161 C
    have I:=Nat.pow_le_pow_left (show 2 ≤ b by omega) t
    dsimp[t] at *;omega
  induction j with
  | zero=>
    rw[add_zero,show 2*t=t+t by omega,pow_add]
    have I:C ≤ b^t:=by dsimp[t] at *;omega
    have J:t+t+1 < b^t:=by omega
    exact Nat.mul_lt_mul_of_le_of_lt I J (pow_pos (by omega) _)
  | succ j ih=>
    rw[show 2*t+(j+1)=2*t+j+1 by omega,pow_succ]
    have I:C*(2*t+j+1+1) ≤ 2*(C*(2*t+j+1)):=by nlinarith only[Nat.zero_le (C*(2*t+j))]
    have J:2*(C*(2*t+j+1)) < 2*b^(2*t+j):=Nat.mul_lt_mul_of_pos_left (ih (by dsimp[t];omega)) (by decide)
    have K:2*b^(2*t+j) ≤ b^(2*t+j)*b:=by rw[mul_comm 2];exact Nat.mul_le_mul_left _ (by omega)
    exact I.trans_lt (J.trans_le K)

/-- A single finite seed/period certificate (in any base) implies
arbitrarily late checkpoints with the same prescribed alignment and
unconditional extinction of the unique short-grid geometric exception. -/
theorem cofinal_digits167 (b d e N0 S0 T P L:ℕ)(hb:1 < b)(hT:0 < T)
    (hd:d < b)(he:e < b)(ha:0 < d*b+e)(hN0:b ≤ N0)
    (hSeed:(b^b*b^2-(d*b+e))*S0=(d*b+e)*(maximalGap161 b N0+b)+(d*b+2*e))
    (hPeriod:b^T ≡ 1 [MOD (b-1)*(b^b*b^2-(d*b+e))])
    (hP0:P∣b^(N0+1))(hPT:P∣T):
    ∃ H:ℕ,L ≤ H ∧ b+maximalGap161 b b < H ∧
      H ≡ maximalGap161 b N0+b+S0-N0 [MOD P] ∧
      ∃ k,rumorSeq b H (H-maximalGap161 b b) k=0:=by
  let B:=b^b
  let a:=d*b+e
  let D:=B*b^2-a
  let C:=D+b^2*(B*b+3)
  let l:=2*(C+L+b+N0+5)
  let N:=N0+T*l
  let Q:=maximalGap161 b N+b
  let Q0:=maximalGap161 b N0+b
  change D*S0=a*Q0+(d*b+2*e) at hSeed
  have hA:a < b^2:=by
    dsimp[a]
    have I:(d+1)*b ≤ b*b:=Nat.mul_le_mul_right b (by omega)
    nlinarith only[I,he]
  have hD:0 < D:=by
    have hB:1 ≤ B:=Nat.one_le_pow _ _ (by omega)
    have I:b^2 ≤ B*b^2:=by simpa using Nat.mul_le_mul_right (b^2) hB
    dsimp[D];omega
  obtain ⟨S,hS,_,hAlign⟩:=geometric_period167 b d e N0 S0 T l hb hT hD hSeed hPeriod
  change D*S=a*Q+(d*b+2*e) at hS
  have hTmul:l ≤ T*l:=by simpa using Nat.mul_le_mul_right l (show 1 ≤ T by omega)
  have hN:b ≤ N:=by dsimp[N];omega
  have hNbig:2*(C+5) ≤ N:=by dsimp[N,l] at *;omega
  have hBig:=growth167 b C N hb hNbig
  have hQbig:b^N ≤ Q:=by
    have E:=maxgap_pow_lower161 b N (by omega) (by omega)
    dsimp[Q];omega
  have hLarge:D*(N+1) < Q:=by
    have I:D ≤ C:=by dsimp[C];omega
    exact (Nat.mul_le_mul_right _ I).trans_lt (hBig.trans_le hQbig)
  have hMargin:b^2*(B*b+N+2) < Q:=by
    have I:b^2*(B*b+N+2) ≤ b^2*(B*b+3)*(N+1):=by
      have E:B*b+N+2 ≤ (B*b+3)*(N+1):=by nlinarith only[Nat.zero_le (B*b*N)]
      calc
        _ ≤ b^2*((B*b+3)*(N+1)):=Nat.mul_le_mul_left _ E
        _ = _ := by ring
    have J:b^2*(B*b+3) ≤ C:=by dsimp[C];omega
    exact I.trans_lt ((Nat.mul_le_mul_right _ J).trans_lt (hBig.trans_le hQbig))
  obtain ⟨hSN,hG,hSmall,hHit⟩:=geometric_digits167 b N d e S hb hN hd he ha hS hLarge hMargin
  let H:=Q+S-N
  let H0:=Q0+S0-N0
  change maximalGap161 b N < H at hG
  change rumorSeq b H (H-maximalGap161 b b) (N+2)=0 at hHit
  have hL:L ≤ H:=by
    have I:L ≤ N:=by dsimp[N,l] at *;omega
    have J:=pow_ge_index161 b N hb
    dsimp[H];omega
  have hSize:b+maximalGap161 b b < H:=by
    have I:maximalGap161 b b ≤ maximalGap161 b N:=(maxgap_mono161 b (by omega)) hN
    dsimp[H,Q];omega
  have hE:H+N=Q+S:=by dsimp[H];omega
  have hE0:H0+N0=Q0+S0:=by
    have I:=pow_ge_index161 b N0 hb
    have J:=maxgap_pow_lower161 b N0 (by omega) (by omega)
    dsimp[H0,Q0];omega
  have hM:=hAlign P hP0 hPT
  change Q+S+N0 ≡ Q0+S0+N [MOD P] at hM
  rw[←hE,←hE0,show H+N+N0=H+(N0+N) by ring,show H0+N0+N=H0+(N0+N) by ring] at hM
  have hM':H ≡ H0 [MOD P]:=Nat.ModEq.add_right_cancel' _ hM
  exact ⟨H,hL,hSize,hM',N+2,hHit⟩

end PrimeImage155
namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- Small modular certificates, rather than construction of the enormous
integer b^(N0+1), suffice to generate genuine cofinal exceptions. -/
theorem residue_certificate167 (b d e N0 T P r q s u L:ℕ)(hb:1 < b)(hT:0 < T)
    (hd:d < b)(he:e < b)(ha:0 < d*b+e)(hN0:b ≤ N0)
    (hPow:b^(N0+1)%((b-1)*(b^b*b^2-(d*b+e))*P)=r)
    (hQ:r+b*(b-2)=(b-1)*q)
    (hS:(d*b+e)*q+(d*b+2*e)=(b^b*b^2-(d*b+e))*s)
    (hAlign:q+s ≡ u+N0 [MOD P])
    (hPeriod:b^T ≡ 1 [MOD (b-1)*(b^b*b^2-(d*b+e))])
    (hP0:P∣b^(N0+1))(hPT:P∣T):
    ∃ H:ℕ,L ≤ H ∧ b+maximalGap161 b b < H ∧ H ≡ u [MOD P] ∧
      ∃ k,rumorSeq b H (H-maximalGap161 b b) k=0:=by
  let a:=d*b+e
  let D:=b^b*b^2-a
  let m:=(b-1)*D*P
  let Q:=maximalGap161 b N0+b
  let v:=b^(N0+1)/m
  change b^(N0+1)%m=r at hPow
  change a*q+(d*b+2*e)=D*s at hS
  have hDiv:b^(N0+1)=r+m*v:=by
    have E:=Nat.mod_add_div (b^(N0+1)) m
    rwa[hPow,eq_comm] at E
  have hI:(b-1)*Q=b^(N0+1)+b*(b-2):=gap_identity165 b N0 hb
  have hQu:Q=q+D*P*v:=by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b-1 by omega)
    rw[hI,hDiv]
    dsimp[m]
    nlinarith only[hQ]
  let S:=s+a*P*v
  have hSeed:D*S=a*Q+(d*b+2*e):=by
    rw[hQu];dsimp[S];nlinarith only[hS]
  have hMod:Q+S ≡ q+s [MOD P]:=by
    rw[hQu];dsimp[S]
    have I:q+D*P*v+(s+a*P*v)=q+s+P*((D+a)*v):=by ring
    rw[I]
    unfold Nat.ModEq
    rw[Nat.add_mul_mod_self_left]
  have hSum:Q+S ≡ u+N0 [MOD P]:=hMod.trans hAlign
  have hN: N0 ≤ Q+S:=by
    have I:=pow_ge_index161 b N0 hb
    have J:=maxgap_pow_lower161 b N0 (by omega) (by omega)
    dsimp[Q];omega
  have hM:Q+S-N0 ≡ u [MOD P]:=by
    apply Nat.ModEq.add_right_cancel' N0
    rw[Nat.sub_add_cancel hN]
    exact hSum
  obtain ⟨H,hL,hSize,hH,k,hk⟩:=cofinal_digits167 b d e N0 S T P L hb hT hd he ha hN0 hSeed hPeriod hP0 hPT
  exact ⟨H,hL,hSize,hH.trans hM,k,hk⟩

end PrimeImage155
namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem cofinal_6_0_167 (L:ℕ):
    ∃ H:ℕ,L ≤ H ∧ 6+maximalGap161 6 6 < H ∧ H ≡ 0 [MOD 279936] ∧
      ∃ k,rumorSeq 6 H (H-maximalGap161 6 6) k=0:=by
  apply residue_certificate167 6 2 5 22129566538 26121108096 279936 1664337373056 332867474616 3369106 0 L
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ExactMod165.residue167 6 (22129566538+1) (((6:ℕ)-1)*(6^6*6^2-(2*6+5))*279936) 2350901128320 36 1664337373056
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · decide
  · exact ExactMod165.period167 6 26121108096 (((6:ℕ)-1)*(6^6*6^2-(2*6+5))) 8397995 36
      (by decide) (by decide) (by decide)
  · change (6:ℕ)^(6+1)∣(6:ℕ)^(22129566538+1)
    exact pow_dvd_pow 6 (by decide)
  · decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem cofinal_8_0_167 (L:ℕ):
    ∃ H:ℕ,L ≤ H ∧ 8+maximalGap161 8 8 < H ∧ H ≡ 0 [MOD 134217728] ∧
      ∃ k,rumorSeq 8 H (H-maximalGap161 8 8) k=0:=by
  apply residue_certificate167 8 5 1 51996768542417894 72057591219355648 134217728 311549417633087488 44507059661869648 1699467670 0 L
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ExactMod165.residue167 8 (51996768542417894+1) (((8:ℕ)-1)*(8^8*8^2-(5*8+1))*134217728) 1008806278010503168 57 311549417633087488
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · decide
  · exact ExactMod165.period167 8 72057591219355648 (((8:ℕ)-1)*(8^8*8^2-(5*8+1))) 7516192481 57
      (by decide) (by decide) (by decide)
  · change (8:ℕ)^(8+1)∣(8:ℕ)^(51996768542417894+1)
    exact pow_dvd_pow 8 (by decide)
  · decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem cofinal_9_0_167 (L:ℕ):
    ∃ H:ℕ,L ≤ H ∧ 9+maximalGap161 9 9 < H ∧ H ≡ 0 [MOD 3486784401] ∧
      ∃ k,rumorSeq 9 H (H-maximalGap161 9 9) k=0:=by
  apply residue_certificate167 9 1 1 18659596545157808464 54709494546578865399 3486784401 698093150211275998977 87261643776409499880 27807105589 0 L
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ExactMod165.residue167 9 (18659596545157808464+1) (((9:ℕ)-1)*(9^9*9^2-(1*9+1))*3486784401) 875351912773156121592 67 698093150211275998977
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · decide
  · exact ExactMod165.period167 9 54709494546578865399 (((9:ℕ)-1)*(9^9*9^2-(1*9+1))) 251048476792 67
      (by decide) (by decide) (by decide)
  · change (9:ℕ)^(9+1)∣(9:ℕ)^(18659596545157808464+1)
    exact pow_dvd_pow 9 (by decide)
  · decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem cofinal_10_0_167 (L:ℕ):
    ∃ H:ℕ,L ≤ H ∧ 10+maximalGap161 10 10 < H ∧ H ≡ 0 [MOD 100000000000] ∧
      ∃ k,rumorSeq 10 H (H-maximalGap161 10 10) k=0:=by
  apply residue_certificate167 10 1 1 24603337707090909090908 24999999999700000000000 100000000000 801652892545000000000000 89072543616111111111120 979797979788 0 L
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ExactMod165.residue167 10 (24603337707090909090908+1) (((10:ℕ)-1)*(10^10*10^2-(1*10+1))*100000000000) 899999999990100000000000 76 801652892545000000000000
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · decide
  · exact ExactMod165.period167 10 24999999999700000000000 (((10:ℕ)-1)*(10^10*10^2-(1*10+1))) 8999999999901 76
      (by decide) (by decide) (by decide)
  · change (10:ℕ)^(10+1)∣(10:ℕ)^(24603337707090909090908+1)
    exact pow_dvd_pow 10 (by decide)
  · decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem cofinal_11_0_167 (L:ℕ):
    ∃ H:ℕ,L ≤ H ∧ 11+maximalGap161 11 11 < H ∧ H ≡ 0 [MOD 3138428376721] ∧
      ∃ k,rumorSeq 11 H (H-maximalGap161 11 11) k=0:=by
  apply residue_certificate167 11 3 1 77932875554684556158374477 108347059433773877048645016 3138428376721 1036232776037811761864727921 103623277603781176186472802 102054306273599 0 L
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ExactMod165.residue167 11 (77932875554684556158374477+1) (((11:ℕ)-1)*(11^11*11^2-(3*11+1))*3138428376721) 1083470594337770154770217370 88 1036232776037811761864727921
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · decide
  · exact ExactMod165.period167 11 108347059433773877048645016 (((11:ℕ)-1)*(11^11*11^2-(3*11+1))) 345227121438970 88
      (by decide) (by decide) (by decide)
  · change (11:ℕ)^(11+1)∣(11:ℕ)^(77932875554684556158374477+1)
    exact pow_dvd_pow 11 (by decide)
  · decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem cofinal_11_10_167 (L:ℕ):
    ∃ H:ℕ,L ≤ H ∧ 11+maximalGap161 11 11 < H ∧ H ≡ 10 [MOD 3138428376721] ∧
      ∃ k,rumorSeq 11 H (H-maximalGap161 11 11) k=0:=by
  apply residue_certificate167 11 3 1 46976572859330454919374157 108347059433773877048645016 3138428376721 1036232776037811761864727921 103623277603781176186472802 102054306273599 10 L
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ExactMod165.residue167 11 (46976572859330454919374157+1) (((11:ℕ)-1)*(11^11*11^2-(3*11+1))*3138428376721) 1083470594337770154770217370 88 1036232776037811761864727921
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · decide
  · exact ExactMod165.period167 11 108347059433773877048645016 (((11:ℕ)-1)*(11^11*11^2-(3*11+1))) 345227121438970 88
      (by decide) (by decide) (by decide)
  · change (11:ℕ)^(11+1)∣(11:ℕ)^(46976572859330454919374157+1)
    exact pow_dvd_pow 11 (by decide)
  · decide

end PrimeImage155
namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- The arithmetic result is a genuinely cofinal family of short grids for
which every deficient positive endpoint is already known to terminate,
including at composite bases. -/
theorem cofinal_closed_short_grids167 (b L:ℕ)(hb:1 < b)
    (hC:∀ l:ℕ,∃ H:ℕ,l ≤ H ∧ b+maximalGap161 b b < H ∧
      H ≡ 0 [MOD b^(b+1)] ∧ ∃ k,rumorSeq b H (H-maximalGap161 b b) k=0):
    ∃ K:ℕ,b ≤ K ∧ L+2*b ≤ b^(b+1)*K ∧
      ∀ y∈terminalGrid b b K,0 < gridDeficit159 b b K y→
        ∃ k,rumorSeq b (b^(b+1)*K) y k=0:=by
  let P:=b^(b+1)
  obtain ⟨H,hL,hSize,hMod,k,hk⟩:=hC (L+2*b+P*b)
  have hD:P∣H:=Nat.dvd_of_mod_eq_zero (by simpa[Nat.ModEq,P] using hMod)
  obtain ⟨K,hK⟩:=hD
  have hPK:P*b ≤ P*K:=by rw[←hK];omega
  have hKb:b ≤ K:=Nat.le_of_mul_le_mul_left hPK (pow_pos (by omega) _)
  refine ⟨K,hKb,?_,?_⟩
  · change L+2*b ≤ P*K;rw[←hK];omega
  · intro y hy hDef
    have E:=short_deficit_geometric161 b K y hb hKb hy hDef
    change y=P*K-maximalGap161 b b at E
    rw[←hK] at E
    refine ⟨k,?_⟩
    change rumorSeq b (P*K) y k=0
    rw[←hK,E]
    exact hk

/-- The new cofinal grid certificates apply to four composite bases and
an additional prime base, not only binary or small-prime grids. -/
theorem new_cofinal_grids167 (b L:ℕ)(hb:b=6 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11):
    ∃ K:ℕ,b ≤ K ∧ L+2*b ≤ b^(b+1)*K ∧
      ∀ y∈terminalGrid b b K,0 < gridDeficit159 b b K y→
        ∃ k,rumorSeq b (b^(b+1)*K) y k=0:=by
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact cofinal_closed_short_grids167 6 L (by decide) cofinal_6_0_167
  · exact cofinal_closed_short_grids167 8 L (by decide) cofinal_8_0_167
  · exact cofinal_closed_short_grids167 9 L (by decide) cofinal_9_0_167
  · exact cofinal_closed_short_grids167 10 L (by decide) cofinal_10_0_167
  · exact cofinal_closed_short_grids167 11 L (by decide) cofinal_11_0_167

end PrimeImage155
namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private def wordOffset171 (b t a:ℕ):ℕ:=(t+1)*a-wordCode b t a

theorem word_offset_bounds171 (b t a:ℕ)(hb:0 < b):
    a ≤ wordOffset171 b t a ∧ wordOffset171 b t a ≤ (t+1)*a ∧
    wordOffset171 b t a+wordCode b t a=(t+1)*a:=by
  have E:=word_code_bound159 b t a hb
  have F:t*a+a=(t+1)*a:=by ring
  unfold wordOffset171
  omega

private theorem return171 (b H N G Q S t:ℕ)(hb:1 < b)(hN:b ≤ N)
    (hG:G=maximalGap161 b N)(hQ:Q=G+b)
    (hSN:N < S+b)(hHS:H+N=Q+S)(hSmall:b^b*(S+b) < H)
    (hHit:rumorSeq b (Q+S) (b^b*S) t=0):
    G < H ∧ b^b*(H-G+N) < H ∧
    rumorSeq b H (H-maximalGap161 b b) (N+t)=0:=by
  have hGlt:G < H:=by omega
  have hSub:H-G+N=S+b:=by omega
  have hSmall':b^b*(H-G+N) < H:=by rwa[hSub]
  have hStep:=geometric_common161 b H b N b hb (by omega) le_rfl hN
    (by rw[←hG];exact hGlt) (by rw[←hG];exact hSmall')
  rw[←hG,hSub,show S+b-b=S by omega] at hStep
  have E:=shifted155 b H (H-maximalGap161 b b) N t
  rw[hStep,hHS,hHit] at E
  exact ⟨hGlt,hSmall',E.symm⟩

/-- A quotient word of arbitrary finite length gives a sufficient affine
certificate, with the exact margin needed to realize the word as a moving
modulus orbit. No fixed-tail length is assumed. -/
theorem geometric_word171 (b N t a S:ℕ)(hb:1 < b)(hN:b ≤ N)
    (ha:0 < a)(haLt:a < b^t)
    (hSeed:(b^b*b^t-a)*S=a*(maximalGap161 b N+b)+wordOffset171 b t a)
    (hLarge:(b^b*b^t-a)*(N+1) < maximalGap161 b N+b)
    (hMargin:b^t*(b^b*b+N+t+1) < maximalGap161 b N+b):
    let Q:=maximalGap161 b N+b
    let H:=Q+S-N
    N < S ∧ maximalGap161 b N < H ∧ b^b*(H-maximalGap161 b N+N) < H ∧
      rumorSeq b H (H-maximalGap161 b b) (N+t)=0:=by
  let B:=b^b
  let Q:=maximalGap161 b N+b
  let C:=wordOffset171 b t a
  let D:=B*b^t-a
  let H:=Q+S-N
  change D*S=a*Q+C at hSeed
  change D*(N+1) < Q at hLarge
  change b^t*(B*b+N+t+1) < Q at hMargin
  have hB:0 < B:=pow_pos (by omega) _
  obtain ⟨hCa,hC',hCode⟩:=word_offset_bounds171 b t a (by omega)
  change C≤(t+1)*a at hC'
  change C+wordCode b t a=(t+1)*a at hCode
  have hC:C ≤ (t+1)*b^t:=hC'.trans (Nat.mul_le_mul_left _ haLt.le)
  have hDpos:0 < D:=by
    have I:b^t ≤ B*b^t:=by simpa using Nat.mul_le_mul_right (b^t) (show 1 ≤ B by omega)
    dsimp[D];omega
  have hD:D+a=B*b^t:=by dsimp[D];omega
  have hSN:N < S:=by
    by_contra hn
    have I:D*S ≤ D*(N+1):=Nat.mul_le_mul_left D (by omega)
    have J:Q ≤ a*Q:=by simpa using Nat.mul_le_mul_right Q (show 1 ≤ a by omega)
    omega
  have hHS:H+N=Q+S:=by dsimp[H];omega
  have hDiff2:(B-1)*a+B ≤ D:=by
    have I:B*(a+1) ≤ B*b^t:=Nat.mul_le_mul_left B (by omega)
    have J:B-1+1=B:=by omega
    have Jm:=congrArg (fun z:ℕ=>z*a) J
    nlinarith only[I,Jm,hD]
  have hBD:(B-1)*C ≤ B*((t+1)*b^t):=Nat.mul_le_mul (by omega) hC
  have hDK:D*(B*b+N) ≤ (B*b^t)*(B*b+N):=Nat.mul_le_mul_right _ (by omega)
  have hMQ:B*(b^t*(B*b+N+t+1)) < B*Q:=Nat.mul_lt_mul_of_pos_left hMargin hB
  have hErr:(B-1)*C+D*(B*b+N) < B*Q:=by nlinarith only[hBD,hDK,hMQ]
  have hMul:((B-1)*a+B)*Q ≤ D*Q:=Nat.mul_le_mul_right Q hDiff2
  have hSE: D*((B-1)*S)=(B-1)*(a*Q+C):=by rw[←hSeed];ring
  have hSmall:B*(S+b) < H:=by
    by_contra hn
    have hI:H ≤ B*(S+b):=by omega
    have hII:Q ≤ (B-1)*S+B*b+N:=by
      have J:B-1+1=B:=by omega
      nlinarith only[hI,hHS,J]
    have hIII:D*Q ≤ D*((B-1)*S+B*b+N):=Nat.mul_le_mul_left D hII
    have hR:D*((B-1)*S+B*b+N)=(B-1)*(a*Q+C)+D*(B*b+N):=by
      rw[show (B-1)*S+B*b+N=(B-1)*S+(B*b+N) by ring,Nat.mul_add,hSE]
    rw[hR] at hIII
    nlinarith only[hIII,hMul,hErr]
  have hAff:0+(Q+S+t+1)*a=b^t*(B*S)+wordCode b t a:=by
    have I: (D+a)*S=(B*b^t)*S:=congrArg (fun x:ℕ=>x*S) hD
    nlinarith only[I,hSeed,hCode]
  have hMarg:b^(t+1)-1≤Q+S+t:=by
    have I:b≤B*b+N+t+1:=by
      have J:b≤B*b:=by simpa using Nat.mul_le_mul_right b (show 1≤B by omega)
      omega
    have J:=Nat.mul_le_mul_left (b^t) I
    rw[←pow_succ] at J
    omega
  have hHit:rumorSeq b (Q+S) (B*S) t=0:=(inverse_margin159 b (Q+S) (B*S) t a 0 hb haLt (by omega) hAff).1
  obtain ⟨hG,hSmall',hReturn⟩:=return171 b H N (maximalGap161 b N) Q S t hb hN rfl rfl (by omega) hHS hSmall hHit
  exact ⟨hSN,hG,hSmall',hReturn⟩

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

theorem geometric_period171 (b t a N0 S0 T l:ℕ)(hb:1 < b)(hT:0 < T)
    (hD:0 < b^b*b^t-a)
    (hSeed:(b^b*b^t-a)*S0=a*(maximalGap161 b N0+b)+wordOffset171 b t a)
    (hPeriod:b^T ≡ 1 [MOD (b-1)*(b^b*b^t-a)]):
    let N:=N0+T*l
    let D:=b^b*b^t-a
    ∃ S:ℕ,D*S=a*(maximalGap161 b N+b)+wordOffset171 b t a ∧
      S0 ≤ S ∧ ∀ P:ℕ,P∣b^(N0+1)→P∣T→
      maximalGap161 b N+b+S+N0 ≡ maximalGap161 b N0+b+S0+N [MOD P]:=by
  let N:=N0+T*l
  let D:=b^b*b^t-a
  let Q:=maximalGap161 b N+b
  let Q0:=maximalGap161 b N0+b
  let m:=(b-1)*D
  change 0 < D at hD
  change D*S0=a*Q0+wordOffset171 b t a at hSeed
  have hm:0 < m:=Nat.mul_pos (by omega) hD
  have hP:b^(T*l) ≡ 1 [MOD m]:=by
    have E:=hPeriod.pow l
    rw[←pow_mul,one_pow] at E
    exact E
  have hF:∃ v:ℕ,b^(T*l)=1+m*v:=by
    have hPos:1 ≤ b^(T*l):=Nat.one_le_pow _ _ (by omega)
    have I:m∣b^(T*l)-1:=(Nat.modEq_iff_dvd' hPos).mp hP.symm
    obtain ⟨v,hv⟩:=I
    exact ⟨v,by omega⟩
  obtain ⟨v,hv⟩:=hF
  have hPow:b^(N+1)=b^(N0+1)*b^(T*l):=by
    dsimp[N];rw[show N0+T*l+1=N0+1+T*l by omega,pow_add]
  have hId: (b-1)*Q=b^(N+1)+b*(b-2):=gap_identity165 b N hb
  have hId0:(b-1)*Q0=b^(N0+1)+b*(b-2):=gap_identity165 b N0 hb
  have hQ:Q=Q0+D*b^(N0+1)*v:=by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b-1 by omega)
    rw[hId,hPow,hv]
    dsimp[m]
    nlinarith only[hId0]
  let S:=S0+a*b^(N0+1)*v
  have hS:D*S=a*Q+wordOffset171 b t a:=by
    rw[hQ]
    dsimp[S]
    nlinarith only[hSeed]
  refine ⟨S,hS,by dsimp[S];omega,?_⟩
  intro P hP0 hPT
  have hPQ:Q ≡ Q0 [MOD P]:=by
    rw[hQ]
    obtain ⟨q,hq⟩:=hP0
    rw[hq,show D*(P*q)*v=P*(D*q*v) by ring]
    unfold Nat.ModEq
    rw[Nat.add_mul_mod_self_left]
  have hPS:S ≡ S0 [MOD P]:=by
    dsimp[S]
    obtain ⟨q,hq⟩:=hP0
    rw[hq,show a*(P*q)*v=P*(a*q*v) by ring]
    unfold Nat.ModEq
    rw[Nat.add_mul_mod_self_left]
  have hPN:N ≡ N0 [MOD P]:=by
    dsimp[N]
    obtain ⟨q,hq⟩:=hPT
    rw[hq,show P*q*l=P*(q*l) by ring]
    unfold Nat.ModEq
    rw[Nat.add_mul_mod_self_left]
  change Q+S+N0 ≡ Q0+S0+N [MOD P]
  exact (hPQ.add hPS).add hPN.symm

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

theorem cofinal_word171 (b t a N0 S0 T P L:ℕ)(hb:1 < b)(hT:0 < T)
    (ha:0 < a)(hA:a < b^t)(hN0:b ≤ N0)
    (hSeed:(b^b*b^t-a)*S0=a*(maximalGap161 b N0+b)+wordOffset171 b t a)
    (hPeriod:b^T ≡ 1 [MOD (b-1)*(b^b*b^t-a)])
    (hP0:P∣b^(N0+1))(hPT:P∣T):
    ∃ H:ℕ,L ≤ H ∧ b+maximalGap161 b b < H ∧
      H ≡ maximalGap161 b N0+b+S0-N0 [MOD P] ∧
      ∃ k,rumorSeq b H (H-maximalGap161 b b) k=0:=by
  let B:=b^b
  let D:=B*b^t-a
  let C:=D+b^t*(B*b+t+2)
  let l:=2*(C+L+b+N0+5)
  let N:=N0+T*l
  let Q:=maximalGap161 b N+b
  let Q0:=maximalGap161 b N0+b
  change D*S0=a*Q0+wordOffset171 b t a at hSeed
  have hD:0 < D:=by
    have hB:1 ≤ B:=Nat.one_le_pow _ _ (by omega)
    have I:b^t ≤ B*b^t:=by simpa using Nat.mul_le_mul_right (b^t) hB
    dsimp[D];omega
  obtain ⟨S,hS,_,hAlign⟩:=geometric_period171 b t a N0 S0 T l hb hT hD hSeed hPeriod
  change D*S=a*Q+wordOffset171 b t a at hS
  have hTmul:l ≤ T*l:=by simpa using Nat.mul_le_mul_right l (show 1 ≤ T by omega)
  have hN:b ≤ N:=by dsimp[N];omega
  have hNbig:2*(C+5) ≤ N:=by dsimp[N,l] at *;omega
  have hBig:=growth167 b C N hb hNbig
  have hQbig:b^N ≤ Q:=by
    have E:=maxgap_pow_lower161 b N (by omega) (by omega)
    dsimp[Q];omega
  have hLarge:D*(N+1) < Q:=by
    have I:D ≤ C:=by dsimp[C];omega
    exact (Nat.mul_le_mul_right _ I).trans_lt (hBig.trans_le hQbig)
  have hMargin:b^t*(B*b+N+t+1) < Q:=by
    have I:b^t*(B*b+N+t+1) ≤ b^t*(B*b+t+2)*(N+1):=by
      have E:B*b+N+t+1 ≤ (B*b+t+2)*(N+1):=by nlinarith only[Nat.zero_le (B*b*N)]
      calc
        _ ≤ b^t*((B*b+t+2)*(N+1)):=Nat.mul_le_mul_left _ E
        _ = _ := by ring
    have J:b^t*(B*b+t+2) ≤ C:=by dsimp[C];omega
    exact I.trans_lt ((Nat.mul_le_mul_right _ J).trans_lt (hBig.trans_le hQbig))
  obtain ⟨hSN,hG,hSmall,hHit⟩:=geometric_word171 b N t a S hb hN ha hA hS hLarge hMargin
  let H:=Q+S-N
  let H0:=Q0+S0-N0
  change maximalGap161 b N < H at hG
  change rumorSeq b H (H-maximalGap161 b b) (N+t)=0 at hHit
  have hL:L ≤ H:=by
    have I:L ≤ N:=by dsimp[N,l] at *;omega
    have J:=pow_ge_index161 b N hb
    dsimp[H];omega
  have hSize:b+maximalGap161 b b < H:=by
    have I:maximalGap161 b b ≤ maximalGap161 b N:=(maxgap_mono161 b (by omega)) hN
    dsimp[H,Q];omega
  have hE:H+N=Q+S:=by dsimp[H];omega
  have hE0:H0+N0=Q0+S0:=by
    have I:=pow_ge_index161 b N0 hb
    have J:=maxgap_pow_lower161 b N0 (by omega) (by omega)
    dsimp[H0,Q0];omega
  have hM:=hAlign P hP0 hPT
  change Q+S+N0 ≡ Q0+S0+N [MOD P] at hM
  rw[←hE,←hE0,show H+N+N0=H+(N0+N) by ring,show H0+N0+N=H0+(N0+N) by ring] at hM
  have hM':H ≡ H0 [MOD P]:=Nat.ModEq.add_right_cancel' _ hM
  exact ⟨H,hL,hSize,hM',N+t,hHit⟩

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

theorem residue_certificate171 (b t a N0 T P r q s u L:ℕ)(hb:1 < b)(hT:0 < T)
    (ha:0 < a)(hA:a < b^t)(hN0:b ≤ N0)
    (hPow:b^(N0+1)%((b-1)*(b^b*b^t-a)*P)=r)
    (hQ:r+b*(b-2)=(b-1)*q)
    (hS:a*q+wordOffset171 b t a=(b^b*b^t-a)*s)
    (hAlign:q+s ≡ u+N0 [MOD P])
    (hPeriod:b^T ≡ 1 [MOD (b-1)*(b^b*b^t-a)])
    (hP0:P∣b^(N0+1))(hPT:P∣T):
    ∃ H:ℕ,L ≤ H ∧ b+maximalGap161 b b < H ∧ H ≡ u [MOD P] ∧
      ∃ k,rumorSeq b H (H-maximalGap161 b b) k=0:=by
  let D:=b^b*b^t-a
  let m:=(b-1)*D*P
  let Q:=maximalGap161 b N0+b
  let v:=b^(N0+1)/m
  change b^(N0+1)%m=r at hPow
  change a*q+wordOffset171 b t a=D*s at hS
  have hDiv:b^(N0+1)=r+m*v:=by
    have E:=Nat.mod_add_div (b^(N0+1)) m
    rwa[hPow,eq_comm] at E
  have hI:(b-1)*Q=b^(N0+1)+b*(b-2):=gap_identity165 b N0 hb
  have hQu:Q=q+D*P*v:=by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b-1 by omega)
    rw[hI,hDiv]
    dsimp[m]
    nlinarith only[hQ]
  let S:=s+a*P*v
  have hSeed:D*S=a*Q+wordOffset171 b t a:=by
    rw[hQu];dsimp[S];nlinarith only[hS]
  have hMod:Q+S ≡ q+s [MOD P]:=by
    rw[hQu];dsimp[S]
    have I:q+D*P*v+(s+a*P*v)=q+s+P*((D+a)*v):=by ring
    rw[I]
    unfold Nat.ModEq
    rw[Nat.add_mul_mod_self_left]
  have hSum:Q+S ≡ u+N0 [MOD P]:=hMod.trans hAlign
  have hN: N0 ≤ Q+S:=by
    have I:=pow_ge_index161 b N0 hb
    have J:=maxgap_pow_lower161 b N0 (by omega) (by omega)
    dsimp[Q];omega
  have hM:Q+S-N0 ≡ u [MOD P]:=by
    apply Nat.ModEq.add_right_cancel' N0
    rw[Nat.sub_add_cancel hN]
    exact hSum
  obtain ⟨H,hL,hSize,hH,k,hk⟩:=cofinal_word171 b t a N0 S T P L hb hT ha hA hN0 hSeed hPeriod hP0 hPT
  exact ⟨H,hL,hSize,hH.trans hM,k,hk⟩

end PrimeImage155
namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- A finite modular seed and a period control the whole compatible class
modulo gcd(T,P), not only the particular alignment supplied by the seed.
Chinese remaindering changes the starting exponent while preserving the
computed residue modulo the product (b−1)DP. -/
theorem residue_class171 (b t a N0 T P r q s u L:ℕ)(hb:1 < b)(hT:0 < T)(hP:0 < P)
    (ha:0 < a)(hA:a < b^t)(hN0:b ≤ N0)
    (hPow:b^(N0+1)%((b-1)*(b^b*b^t-a)*P)=r)
    (hQ:r+b*(b-2)=(b-1)*q)
    (hS:a*q+wordOffset171 b t a=(b^b*b^t-a)*s)
    (hPeriod:b^T ≡ 1 [MOD (b-1)*(b^b*b^t-a)])
    (hP0:P∣b^(N0+1))
    (hCompat:N0 ≡ q+s+(P-u%P) [MOD Nat.gcd T P]):
    ∃ H:ℕ,L ≤ H ∧ b+maximalGap161 b b < H ∧ H ≡ u [MOD P] ∧
      ∃ k,rumorSeq b H (H-maximalGap161 b b) k=0:=by
  let D:=b^b*b^t-a
  let m:=(b-1)*D
  let c:=Nat.chineseRemainder' hCompat
  let N:=c.val+T*P*(N0+1)
  have hc1:c.val≡N0 [MOD T]:=c.property.1
  have hc2:c.val≡q+s+(P-u%P) [MOD P]:=c.property.2
  have hN0N:N0≤N:=by
    have I:1≤T*P:=Nat.mul_pos hT hP
    have J:=Nat.mul_le_mul_right (N0+1) I
    dsimp[N];omega
  have hN1:N≡N0 [MOD T]:=by
    change N%T=N0%T
    dsimp[N]
    rw[show T*P*(N0+1)=T*(P*(N0+1)) by ring,Nat.add_mul_mod_self_left]
    exact hc1
  have hN2:N≡q+s+(P-u%P) [MOD P]:=by
    change N%P=(q+s+(P-u%P))%P
    dsimp[N]
    rw[show T*P*(N0+1)=P*(T*(N0+1)) by ring,Nat.add_mul_mod_self_left]
    exact hc2
  obtain ⟨l,hl⟩:=(Nat.modEq_iff_dvd' hN0N).mp hN1.symm
  have hNeq:N=N0+T*l:=by omega
  have hPmod:b^(T*l)≡1 [MOD m]:=by
    have E:=hPeriod.pow l
    rw[←pow_mul,one_pow] at E
    exact E
  have hPow1:1≤b^(T*l):=Nat.one_le_pow _ _ (by omega)
  obtain ⟨v,hv⟩:=(Nat.modEq_iff_dvd' hPow1).mp hPmod.symm
  have hV:b^(T*l)=1+m*v:=by omega
  have hPowN:b^(N+1)=b^(N0+1)*(1+m*v):=by
    rw[hNeq,show N0+T*l+1=N0+1+T*l by omega,pow_add,hV]
  have hSame:b^(N+1)%(m*P)=r:=by
    rw[hPowN]
    obtain ⟨w,hw⟩:=hP0
    rw[hw,show P*w*(1+m*v)=P*w+(m*P)*(w*v) by ring,Nat.add_mul_mod_self_left,←hw]
    exact hPow
  have hPad:u+(P-u%P) ≡ 0 [MOD P]:=by
    have hU:u≡u%P [MOD P]:=by simp[Nat.ModEq]
    have hR:u%P < P:=Nat.mod_lt _ hP
    have hEq:u%P+(P-u%P)=P:=by omega
    have E:=hU.add (Nat.ModEq.refl (P-u%P))
    rw[hEq] at E
    exact E.trans (by simp[Nat.ModEq])
  have hAlign:q+s≡u+N [MOD P]:=by
    have E:=hN2.add_left u
    rw[show u+(q+s+(P-u%P))=q+s+(u+(P-u%P)) by ring] at E
    have F: q+s+(u+(P-u%P))≡q+s [MOD P]:=by
      simpa only[add_zero] using (Nat.ModEq.refl (q+s)).add hPad
    exact (E.trans F).symm
  have hNewPeriod:b^(T*P)≡1 [MOD m]:=by
    have E:=hPeriod.pow P
    rw[←pow_mul,one_pow] at E
    exact E
  have hPN:P∣b^(N+1):=hP0.trans (pow_dvd_pow b (by omega))
  exact residue_certificate171 b t a N (T*P) P r q s u L hb (Nat.mul_pos hT hP)
    ha hA (hN0.trans hN0N) hSame hQ hS hAlign hNewPeriod hPN (dvd_mul_left P T)

/-- A coprime period and alignment modulus make every residue equally
accessible, cofinally, from one certificate. -/
theorem residue_all171 (b t a N0 T P r q s:ℕ)(hb:1 < b)(hT:0 < T)(hP:0 < P)
    (ha:0 < a)(hA:a < b^t)(hN0:b ≤ N0)
    (hPow:b^(N0+1)%((b-1)*(b^b*b^t-a)*P)=r)
    (hQ:r+b*(b-2)=(b-1)*q)
    (hS:a*q+wordOffset171 b t a=(b^b*b^t-a)*s)
    (hPeriod:b^T ≡ 1 [MOD (b-1)*(b^b*b^t-a)])
    (hP0:P∣b^(N0+1))(hCP:Nat.Coprime T P):
    ∀ u L:ℕ,∃ H:ℕ,L ≤ H ∧ b+maximalGap161 b b < H ∧ H ≡ u [MOD P] ∧
      ∃ k,rumorSeq b H (H-maximalGap161 b b) k=0:=by
  intro u L
  apply residue_class171 b t a N0 T P r q s u L hb hT hP ha hA hN0 hPow hQ hS hPeriod hP0
  rw[show Nat.gcd T P=1 from hCP]
  simp only[Nat.ModEq,Nat.mod_one]

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem cofinal_class_4_171 (u L:ℕ)(hu:u%2=0):
    ∃ H:ℕ,L ≤ H ∧ 4+maximalGap161 4 4 < H ∧ H ≡ u [MOD 1024] ∧
      ∃ k,rumorSeq 4 H (H-maximalGap161 4 4) k=0:=by
  apply residue_class171 4 3 35 1331 8174 1024 19154944 6384984 13669 u L
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ExactMod165.residue167 4 (1331+1) (((4:ℕ)-1)*(4^4*4^3-35)*1024) 50224128 14 19154944
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · exact ExactMod165.period167 4 8174 (((4:ℕ)-1)*(4^4*4^3-35)) 49047 14
      (by decide) (by decide) (by decide)
  · change (4:ℕ)^(4+1)∣(4:ℕ)^(1331+1)
    exact pow_dvd_pow 4 (by decide)
  · change 1331%2=(6384984+13669+(1024-u%1024))%2
    have I:=Nat.mod_mod_of_dvd u (by decide : 2∣1024)
    have J:u%1024 < 1024:=Nat.mod_lt _ (by decide)
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem cofinal_class_6_171 (u L:ℕ)(hu:u%18=0):
    ∃ H:ℕ,L ≤ H ∧ 6+maximalGap161 6 6 < H ∧ H ≡ u [MOD 279936] ∧
      ∃ k,rumorSeq 6 H (H-maximalGap161 6 6) k=0:=by
  apply residue_class171 6 2 17 862888 1679598 279936 1664337373056 332867474616 3369106 u L
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ExactMod165.residue167 6 (862888+1) (((6:ℕ)-1)*(6^6*6^2-17)*279936) 2350901128320 22 1664337373056
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · exact ExactMod165.period167 6 1679598 (((6:ℕ)-1)*(6^6*6^2-17)) 8397995 22
      (by decide) (by decide) (by decide)
  · change (6:ℕ)^(6+1)∣(6:ℕ)^(862888+1)
    exact pow_dvd_pow 6 (by decide)
  · change 862888%18=(332867474616+3369106+(279936-u%279936))%18
    have I:=Nat.mod_mod_of_dvd u (by decide : 18∣279936)
    have J:u%279936 < 279936:=Nat.mod_lt _ (by decide)
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem cofinal_all_8_171 (u L:ℕ):
    ∃ H:ℕ,L ≤ H ∧ 8+maximalGap161 8 8 < H ∧ H ≡ u [MOD 134217728] ∧
      ∃ k,rumorSeq 8 H (H-maximalGap161 8 8) k=0:=by
  apply residue_all171 8 2 41 262862882 536870891 134217728 311549417633087488 44507059661869648 1699467670
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ExactMod165.residue167 8 (262862882+1) (((8:ℕ)-1)*(8^8*8^2-41)*134217728) 1008806278010503168 30 311549417633087488
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · exact ExactMod165.period167 8 536870891 (((8:ℕ)-1)*(8^8*8^2-41)) 7516192481 30
      (by decide) (by decide) (by decide)
  · change (8:ℕ)^(8+1)∣(8:ℕ)^(262862882+1)
    exact pow_dvd_pow 8 (by decide)
  · decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem cofinal_all_9_171 (u L:ℕ):
    ∃ H:ℕ,L ≤ H ∧ 9+maximalGap161 9 9 < H ∧ H ≡ u [MOD 3486784401] ∧
      ∃ k,rumorSeq 9 H (H-maximalGap161 9 9) k=0:=by
  apply residue_all171 9 2 10 10376209536 15690529799 3486784401 698093150211275998977 87261643776409499880 27807105589
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ExactMod165.residue167 9 (10376209536+1) (((9:ℕ)-1)*(9^9*9^2-10)*3486784401) 875351912773156121592 35 698093150211275998977
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · exact ExactMod165.period167 9 15690529799 (((9:ℕ)-1)*(9^9*9^2-10)) 251048476792 35
      (by decide) (by decide) (by decide)
  · change (9:ℕ)^(9+1)∣(9:ℕ)^(10376209536+1)
    exact pow_dvd_pow 9 (by decide)
  · decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem cofinal_class_10_171 (u L:ℕ)(hu:u%4=0):
    ∃ H:ℕ,L ≤ H ∧ 10+maximalGap161 10 10 < H ∧ H ≡ u [MOD 100000000000] ∧
      ∃ k,rumorSeq 10 H (H-maximalGap161 10 10) k=0:=by
  apply residue_class171 10 2 11 386149143392 999999999988 100000000000 801652892545000000000000 89072543616111111111120 979797979788 u L
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ExactMod165.residue167 10 (386149143392+1) (((10:ℕ)-1)*(10^10*10^2-11)*100000000000) 899999999990100000000000 41 801652892545000000000000
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · exact ExactMod165.period167 10 999999999988 (((10:ℕ)-1)*(10^10*10^2-11)) 8999999999901 41
      (by decide) (by decide) (by decide)
  · change (10:ℕ)^(10+1)∣(10:ℕ)^(386149143392+1)
    exact pow_dvd_pow 10 (by decide)
  · change 386149143392%4=(89072543616111111111120+979797979788+(100000000000-u%100000000000))%4
    have I:=Nat.mod_mod_of_dvd u (by decide : 4∣100000000000)
    have J:u%100000000000 < 100000000000:=Nat.mod_lt _ (by decide)
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem cofinal_all_11_171 (u L:ℕ):
    ∃ H:ℕ,L ≤ H ∧ 11+maximalGap161 11 11 < H ∧ H ≡ u [MOD 3138428376721] ∧
      ∃ k,rumorSeq 11 H (H-maximalGap161 11 11) k=0:=by
  apply residue_all171 11 2 34 24457053480541 34522712143896 3138428376721 1036232776037811761864727921 103623277603781176186472802 102054306273599
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ExactMod165.residue167 11 (24457053480541+1) (((11:ℕ)-1)*(11^11*11^2-34)*3138428376721) 1083470594337770154770217370 46 1036232776037811761864727921
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · exact ExactMod165.period167 11 34522712143896 (((11:ℕ)-1)*(11^11*11^2-34)) 345227121438970 46
      (by decide) (by decide) (by decide)
  · change (11:ℕ)^(11+1)∣(11:ℕ)^(24457053480541+1)
    exact pow_dvd_pow 11 (by decide)
  · decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem cofinal_all_12_171 (u L:ℕ):
    ∃ H:ℕ,L ≤ H ∧ 12+maximalGap161 12 12 < H ∧ H ≡ u [MOD 106993205379072] ∧
      ∃ k,rumorSeq 12 H (H-maximalGap161 12 12) k=0:=by
  apply residue_all171 12 2 107 174928487185874 320627278468315 106993205379072 597260139386462130045840261120 54296376307860193640530932840 4524985367340214
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ExactMod165.residue167 12 (174928487185874+1) (((12:ℕ)-1)*(12^12*12^2-107)*106993205379072) 1511076071641927234285725548544 50 597260139386462130045840261120
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · exact ExactMod165.period167 12 320627278468315 (((12:ℕ)-1)*(12^12*12^2-107)) 14123103110036327 50
      (by decide) (by decide) (by decide)
  · change (12:ℕ)^(12+1)∣(12:ℕ)^(174928487185874+1)
    exact pow_dvd_pow 12 (by decide)
  · decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem cofinal_all_13_171 (u L:ℕ):
    ∃ H:ℕ,L ≤ H ∧ 13+maximalGap161 13 13 < H ∧ H ≡ u [MOD 3937376385699289] ∧
      ∃ k,rumorSeq 13 H (H-maximalGap161 13 13) k=0:=by
  apply residue_all171 13 2 18 6873238551960322 24480209702391212 3937376385699289 473987815873992274764229686250573 39498984656166022897019140520893 13890188916216923
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ExactMod165.residue167 13 (6873238551960322+1) (((13:ℕ)-1)*(13^13*13^2-18)*3937376385699289) 2418457517215332959108748165414852 56 473987815873992274764229686250573
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · exact ExactMod165.period167 13 24480209702391212 (((13:ℕ)-1)*(13^13*13^2-18)) 614230716169088868 56
      (by decide) (by decide) (by decide)
  · change (13:ℕ)^(13+1)∣(13:ℕ)^(6873238551960322+1)
    exact pow_dvd_pow 13 (by decide)
  · decide

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem cofinal_14_0_171 (L:ℕ):
    ∃ H:ℕ,L ≤ H ∧ 14+maximalGap161 14 14 < H ∧ H ≡ 0 [MOD 155568095557812224] ∧
      ∃ k,rumorSeq 14 H (H-maximalGap161 14 14) k=0:=by
  apply residue_certificate171 14 2 173 127181591061733772076154388101926982 169410026488392154419162947177119744 155568095557812224 3927636378755239002105040630368698368 302125875288864538623464663874515272 23998574954569752318 0 L
    (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ExactMod165.residue167 14 (127181591061733772076154388101926982+1) (((14:ℕ)-1)*(14^14*14^2-173)*155568095557812224) 4404660688698196016920621868856672256 119 3927636378755239002105040630368698368
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · decide
  · exact ExactMod165.period167 14 169410026488392154419162947177119744 (((14:ℕ)-1)*(14^14*14^2-173)) 28313393391521822519 119
      (by decide) (by decide) (by decide)
  · change (14:ℕ)^(14+1)∣(14:ℕ)^(127181591061733772076154388101926982+1)
    exact pow_dvd_pow 14 (by decide)
  · decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem cofinal_15_0_171 (L:ℕ):
    ∃ H:ℕ,L ≤ H ∧ 15+maximalGap161 15 15 < H ∧ H ≡ 0 [MOD 6568408355712890625] ∧
      ∃ k,rumorSeq 15 H (H-maximalGap161 15 15) k=0:=by
  apply residue_certificate171 15 2 17 51570466069054288463478653734992532168 323579912455491896190679296569824218750 6568408355712890625 2156452980585734919457013926849365234375 154032355756123922818358137632097516755 26577215321645015413 0 L
    (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ExactMod165.residue167 15 (51570466069054288463478653734992532168+1) (((15:ℕ)-1)*(15^15*15^2-17)*6568408355712890625) 9060237548753773093522935737915039062500 129 2156452980585734919457013926849365234375
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · decide
  · exact ExactMod165.period167 15 323579912455491896190679296569824218750 (((15:ℕ)-1)*(15^15*15^2-17)) 1379365754699707031012 129
      (by decide) (by decide) (by decide)
  · change (15:ℕ)^(15+1)∣(15:ℕ)^(51570466069054288463478653734992532168+1)
    exact pow_dvd_pow 15 (by decide)
  · decide

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- The extra word lengths supply cofinal closed grids in bases four,
twelve, thirteen, fourteen and fifteen. -/
theorem new_cofinal_grids171 (b L:ℕ)(hb:b=4 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15):
    ∃ K:ℕ,b ≤ K ∧ L+2*b ≤ b^(b+1)*K ∧
      ∀ y∈terminalGrid b b K,0 < gridDeficit159 b b K y→
        ∃ k,rumorSeq b (b^(b+1)*K) y k=0:=by
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact cofinal_closed_short_grids167 4 L (by decide) (fun l=>cofinal_class_4_171 0 l (by decide))
  · exact cofinal_closed_short_grids167 12 L (by decide) (cofinal_all_12_171 0)
  · exact cofinal_closed_short_grids167 13 L (by decide) (cofinal_all_13_171 0)
  · exact cofinal_closed_short_grids167 14 L (by decide) cofinal_14_0_171
  · exact cofinal_closed_short_grids167 15 L (by decide) cofinal_15_0_171

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- A single equality in the eventually periodic residue sequence is
sufficient. No assumption that the alignment modulus divides a base power
or that the base is a unit modulo the alignment product is needed. -/
theorem stable_power173 (b N T m : ℕ)
    (h : b^(N+1+T) ≡ b^(N+1) [MOD m]) :
    ∀ l : ℕ, b^(N+T*l+1) ≡ b^(N+1) [MOD m] := by
  intro l
  induction l with
  | zero => simp [Nat.ModEq]
  | succ l ih =>
    have J:=ih.mul_right (b^T)
    rw [←pow_add,←pow_add] at J
    have I:N+T*(l+1)+1=N+T*l+1+T:=by ring
    rw [I]
    exact J.trans h

/-- Stable powers modulo the entire product preserve both affine
quotients, even for an alignment modulus sharing factors with the base. -/
theorem stable_seed173 (b t a N0 N S0 P : ℕ)(hb:1<b)(hN:N0≤N)
    (hSeed:(b^b*b^t-a)*S0=a*(maximalGap161 b N0+b)+wordOffset171 b t a)
    (hStable:b^(N+1) ≡ b^(N0+1) [MOD ((b-1)*(b^b*b^t-a))*P]) :
    ∃ S : ℕ,(b^b*b^t-a)*S=a*(maximalGap161 b N+b)+wordOffset171 b t a ∧
      S0≤S ∧ maximalGap161 b N+b+S ≡ maximalGap161 b N0+b+S0 [MOD P] := by
  let D:=b^b*b^t-a
  let M:=(b-1)*D
  let Q:=maximalGap161 b N+b
  let Q0:=maximalGap161 b N0+b
  have hPowers:b^(N0+1)≤b^(N+1):=Nat.pow_le_pow_right (by omega) (by omega)
  change b^(N+1) ≡ b^(N0+1) [MOD M*P] at hStable
  obtain ⟨v,hv⟩:=(Nat.modEq_iff_dvd' hPowers).mp hStable.symm
  have hEq:b^(N+1)=b^(N0+1)+M*P*v:=by omega
  have hQ:(b-1)*Q=b^(N+1)+b*(b-2):=gap_identity165 b N hb
  have hQ0:(b-1)*Q0=b^(N0+1)+b*(b-2):=gap_identity165 b N0 hb
  have hIdent:Q=Q0+D*P*v:=by
    apply Nat.eq_of_mul_eq_mul_left (show 0<b-1 by omega)
    calc
      (b-1)*Q = b^(N+1)+b*(b-2) := hQ
      _ = (b^(N0+1)+b*(b-2))+(b-1)*(D*P*v) := by
        rw[hEq]
        dsimp[M]
        ring
      _ = (b-1)*(Q0+D*P*v) := by rw[←hQ0];ring
  let S:=S0+a*P*v
  have hNew:D*S=a*Q+wordOffset171 b t a:=by
    change D*S0=a*Q0+wordOffset171 b t a at hSeed
    rw[hIdent]
    dsimp[S]
    nlinarith only[hSeed]
  have hMod:Q+S≡Q0+S0 [MOD P]:=by
    rw[hIdent]
    dsimp[S]
    have I:Q0+D*P*v+(S0+a*P*v)=Q0+S0+P*((D+a)*v):=by ring
    rw[I]
    unfold Nat.ModEq
    rw[Nat.add_mul_mod_self_left]
  exact ⟨S,hNew,by dsimp[S];omega,hMod⟩

/-- From an arbitrary stable affine seed, every compatible class modulo
gcd(T,P) is cofinal, for arbitrary positive P (not just base powers). -/
theorem cofinal_stable173 (b t a N0 S0 T P u L : ℕ)(hb:1<b)(hT:0<T)(hP:0<P)
    (ha:0<a)(hA:a<b^t)(hN0:b≤N0)
    (hSeed:(b^b*b^t-a)*S0=a*(maximalGap161 b N0+b)+wordOffset171 b t a)
    (hStable:b^(N0+1+T) ≡ b^(N0+1) [MOD ((b-1)*(b^b*b^t-a))*P])
    (hCompat:N0 ≡ maximalGap161 b N0+b+S0+(P-u%P) [MOD Nat.gcd T P]) :
    ∃ H:ℕ,L≤H ∧ b+maximalGap161 b b < H ∧ H≡u [MOD P] ∧
      ∃ k,rumorSeq b H (H-maximalGap161 b b) k=0:=by
  let B:=b^b
  let D:=B*b^t-a
  let M:=(b-1)*D
  let C:=D+b^t*(B*b+t+2)
  let Q0:=maximalGap161 b N0+b
  let c:=Nat.chineseRemainder' hCompat
  let R:=2*(C+L+b+N0+5)
  let N:=c.val+T*P*R
  let Q:=maximalGap161 b N+b
  have hc1:c.val≡N0 [MOD T]:=c.property.1
  have hc2:c.val≡Q0+S0+(P-u%P) [MOD P]:=c.property.2
  have hR:R≤T*P*R:=by
    have I:1≤T*P:=Nat.mul_pos hT hP
    simpa using Nat.mul_le_mul_right R I
  have hN0N:N0≤N:=by dsimp[N,R] at *;omega
  have hNL:L≤N:=by dsimp[N,R] at *;omega
  have hNbig:2*(C+5)≤N:=by dsimp[N,R] at *;omega
  have hN1:N≡N0 [MOD T]:=by
    change N%T=N0%T
    dsimp[N]
    rw[show T*P*R=T*(P*R) by ring,Nat.add_mul_mod_self_left]
    exact hc1
  have hN2:N≡Q0+S0+(P-u%P) [MOD P]:=by
    change N%P=(Q0+S0+(P-u%P))%P
    dsimp[N]
    rw[show T*P*R=P*(T*R) by ring,Nat.add_mul_mod_self_left]
    exact hc2
  obtain ⟨l,hl⟩:=(Nat.modEq_iff_dvd' hN0N).mp hN1.symm
  have hNeq:N=N0+T*l:=by omega
  have hPowN:b^(N+1) ≡ b^(N0+1) [MOD M*P]:=by
    rw[hNeq]
    exact stable_power173 b N0 T (M*P) hStable l
  obtain ⟨S,hS,_,hQS⟩:=stable_seed173 b t a N0 N S0 P hb hN0N hSeed hPowN
  change D*S=a*Q+wordOffset171 b t a at hS
  have hPad:u+(P-u%P) ≡ 0 [MOD P]:=by
    have hU:u≡u%P [MOD P]:=by simp[Nat.ModEq]
    have hR':u%P<P:=Nat.mod_lt _ hP
    have E:=hU.add (Nat.ModEq.refl (P-u%P))
    rw[show u%P+(P-u%P)=P by omega] at E
    exact E.trans (by simp[Nat.ModEq])
  have hAlign:Q+S≡u+N [MOD P]:=by
    have E:=hN2.add_left u
    rw[show u+(Q0+S0+(P-u%P))=Q0+S0+(u+(P-u%P)) by ring] at E
    have J:Q0+S0+(u+(P-u%P))≡Q0+S0 [MOD P]:=by
      simpa only[add_zero] using (Nat.ModEq.refl (Q0+S0)).add hPad
    exact hQS.trans (E.trans J).symm
  have hN:b≤N:=hN0.trans hN0N
  have hBig:=growth167 b C N hb hNbig
  have hQbig:b^N≤Q:=by
    have E:=maxgap_pow_lower161 b N (by omega) (by omega)
    dsimp[Q];omega
  have hLarge:D*(N+1)<Q:=by
    have I:D≤C:=by dsimp[C];omega
    exact (Nat.mul_le_mul_right _ I).trans_lt (hBig.trans_le hQbig)
  have hMargin:b^t*(B*b+N+t+1)<Q:=by
    have I:b^t*(B*b+N+t+1)≤b^t*(B*b+t+2)*(N+1):=by
      have E:B*b+N+t+1≤(B*b+t+2)*(N+1):=by nlinarith only[Nat.zero_le (B*b*N)]
      calc
        _ ≤ b^t*((B*b+t+2)*(N+1)):=Nat.mul_le_mul_left _ E
        _ = _ := by ring
    have J:b^t*(B*b+t+2)≤C:=by dsimp[C];omega
    exact I.trans_lt ((Nat.mul_le_mul_right _ J).trans_lt (hBig.trans_le hQbig))
  obtain ⟨hSN,hG,hSmall,hHit⟩:=geometric_word171 b N t a S hb hN ha hA hS hLarge hMargin
  let H:=Q+S-N
  change maximalGap161 b N < H at hG
  change rumorSeq b H (H-maximalGap161 b b) (N+t)=0 at hHit
  have hL:L≤H:=by
    have J:=pow_ge_index161 b N hb
    dsimp[H];omega
  have hSize:b+maximalGap161 b b < H:=by
    have I:maximalGap161 b b ≤ maximalGap161 b N:=(maxgap_mono161 b (by omega)) hN
    dsimp[H,Q];omega
  have hE:H+N=Q+S:=by dsimp[H];omega
  have hM:H≡u [MOD P]:=by
    apply Nat.ModEq.add_right_cancel' N
    rw[hE]
    exact hAlign
  exact ⟨H,hL,hSize,hM,N+t,hHit⟩

/-- Once a seed and an exact period have been certified, alignment in
every residue class extends to every modulus coprime to the base,
carrier and period and to its own Euler totient. -/
theorem cofinal_external_modulus173 (b t a N0 S0 T P : ℕ)(hb:1<b)(hT:0<T)(hP:0<P)
    (ha:0<a)(hA:a<b^t)(hN0:b≤N0)
    (hSeed:(b^b*b^t-a)*S0=a*(maximalGap161 b N0+b)+wordOffset171 b t a)
    (hPeriod:b^T ≡ 1 [MOD (b-1)*(b^b*b^t-a)])
    (hBase:b.Coprime P)(hCarrier:((b-1)*(b^b*b^t-a)).Coprime P)
    (hTP:T.Coprime P)(hEuler:P.totient.Coprime P) :
    ∀ u L : ℕ,∃ H:ℕ,L≤H ∧ b+maximalGap161 b b < H ∧ H≡u [MOD P] ∧
      ∃ k,rumorSeq b H (H-maximalGap161 b b) k=0:=by
  let M:=(b-1)*(b^b*b^t-a)
  let U:=T*P.totient
  have hPhi:0<P.totient:=Nat.totient_pos.mpr hP
  have hU:0<U:=Nat.mul_pos hT hPhi
  have hM:b^U≡1 [MOD M]:=by
    have E:=hPeriod.pow P.totient
    rw[←pow_mul,one_pow] at E
    exact E
  have hPP:b^U≡1 [MOD P]:=by
    have E:=(Nat.ModEq.pow_totient hBase).pow T
    rw[←pow_mul,one_pow,mul_comm P.totient T] at E
    exact E
  have hMulti:b^U≡1 [MOD M*P]:=(Nat.modEq_and_modEq_iff_modEq_mul hCarrier).mp
    ⟨hM,hPP⟩
  have hStable:b^(N0+1+U)≡b^(N0+1) [MOD M*P]:=by
    have E:=hMulti.mul_left (b^(N0+1))
    rwa[←pow_add,mul_one] at E
  have hCop:U.Coprime P:=hTP.mul_left hEuler
  intro u L
  apply cofinal_stable173 b t a N0 S0 U P u L hb hU hP ha hA hN0 hSeed hStable
  rw[show Nat.gcd U P=1 from hCop]
  simp only[Nat.ModEq,Nat.mod_one]

/-- Every prime outside the finite divisors of the base, the affine carrier
and its original period is admissible, in every residue class. -/
theorem cofinal_external_prime173 (b t a N0 S0 T P : ℕ)(hb:1<b)(hT:0<T)(hp:P.Prime)
    (ha:0<a)(hA:a<b^t)(hN0:b≤N0)
    (hSeed:(b^b*b^t-a)*S0=a*(maximalGap161 b N0+b)+wordOffset171 b t a)
    (hPeriod:b^T ≡ 1 [MOD (b-1)*(b^b*b^t-a)])
    (hBase:¬P∣b)(hCarrier:¬P∣(b-1)*(b^b*b^t-a))(hTP:¬P∣T) :
    ∀ u L : ℕ,∃ H:ℕ,L≤H ∧ b+maximalGap161 b b < H ∧ H≡u [MOD P] ∧
      ∃ k,rumorSeq b H (H-maximalGap161 b b) k=0:=by
  have hEuler:P.totient.Coprime P:=by
    rw[Nat.totient_prime hp]
    exact (hp.coprime_iff_not_dvd.mpr (fun D=>
      (not_le_of_gt (show P-1<P by have:=hp.two_le;omega))
        (Nat.le_of_dvd (show 0<P-1 by have:=hp.two_le;omega) D))).symm
  exact cofinal_external_modulus173 b t a N0 S0 T P hb hT hp.pos ha hA hN0 hSeed hPeriod
    (hp.coprime_iff_not_dvd.mpr hBase).symm (hp.coprime_iff_not_dvd.mpr hCarrier).symm
    (hp.coprime_iff_not_dvd.mpr hTP).symm hEuler

/-- A concrete infinite family: binary geometric exceptional starts have
cofinal hits in every residue mod every prime at least five. -/
theorem binary_external_prime173 (P u L:ℕ)(hp:P.Prime)(hP:5≤P) :
    ∃ H:ℕ,L≤H ∧ 2+maximalGap161 2 2 < H ∧ H≡u [MOD P] ∧
      ∃ k,rumorSeq 2 H (H-maximalGap161 2 2) k=0:=by
  have h2:¬P∣2:=fun H=>(not_le_of_gt (show 2<P by omega)) (Nat.le_of_dvd (by decide) H)
  have h3:¬P∣3:=fun H=>(not_le_of_gt (show 3<P by omega)) (Nat.le_of_dvd (by decide) H)
  have C2:P.Coprime 2:=hp.coprime_iff_not_dvd.mpr h2
  have C3:P.Coprime 3:=hp.coprime_iff_not_dvd.mpr h3
  have C27:P.Coprime 27:=by simpa using C3.pow_right 3
  have C18:P.Coprime 18:=by simpa using C2.mul_right (C3.pow_right 2)
  apply cofinal_external_prime173 2 3 5 37 ((5*2^38+7)/27) 18 P
    (by decide) (by decide) hp (by decide) (by decide) (by decide)
  · decide
  · decide
  · exact h2
  · exact hp.coprime_iff_not_dvd.mp C27
  · exact hp.coprime_iff_not_dvd.mp C18

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2200000 in
theorem cofinal_all_17_173 (u L:ℕ):
    ∃ H:ℕ,L≤H ∧ 17+maximalGap161 17 17 < H ∧ H≡u [MOD 14063084452067724991009] ∧
      ∃ k,rumorSeq 17 H (H-maximalGap161 17 17) k=0:=by
  apply residue_all171 17 3 2740 106961564464634153613 494077171085142648120 14063084452067724991009 560768531594559575383837923322324893049830844705 35048033224659973461489870207645305815614427810 23628480129969049505018962
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ExactMod165.residue167 17 (106961564464634153613+1) (((17:ℕ)-1)*(17^17*17^3-2740)*14063084452067724991009) 914490072070893065900216738296324964997389451984 71 560768531594559575383837923322324893049830844705
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · exact ExactMod165.period167 17 494077171085142648120 (((17:ℕ)-1)*(17^17*17^3-2740)) 65027702506361160358381776 71
      (by decide) (by decide) (by decide)
  · change (17:ℕ)^(17+1)∣(17:ℕ)^(106961564464634153613+1)
    exact pow_dvd_pow 17 (by decide)
  · decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2200000 in
theorem cofinal_all_19_173 (u L:ℕ):
    ∃ H:ℕ,L≤H ∧ 19+maximalGap161 19 19 < H ∧ H≡u [MOD 37589973457545958193355601] ∧
      ∃ k,rumorSeq 19 H (H-maximalGap161 19 19) k=0:=by
  apply residue_all171 19 3 78 246855321968348052018154253 3392494830035667952572516210 37589973457545958193355601 2767291632905268461935374007510819419849979737128271745 153738424050292692329743000417267745547221096507126226 883685658076753487272004942
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ExactMod165.residue167 19 (246855321968348052018154253+1) (((19:ℕ)-1)*(19^19*19^3-78)*37589973457545958193355601) 9181713667294484633202044633069043618505237735115400294 94 2767291632905268461935374007510819419849979737128271745
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · exact ExactMod165.period167 19 3392494830035667952572516210 (((19:ℕ)-1)*(19^19*19^3-78)) 244259647527133636340424693894 94
      (by decide) (by decide) (by decide)
  · change (19:ℕ)^(19+1)∣(19:ℕ)^(246855321968348052018154253+1)
    exact pow_dvd_pow 19 (by decide)
  · decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2200000 in
theorem cofinal_all_23_173 (u L:ℕ):
    ∃ H:ℕ,L≤H ∧ 23+maximalGap161 23 23 < H ∧ H≡u [MOD 480250763996501976790165756943041] ∧
      ∃ k,rumorSeq 23 H (H-maximalGap161 23 23) k=0:=by
  apply residue_all171 23 3 6250 4264562531485133228164427250018555 5163671832401413530934912305342730 480250763996501976790165756943041 1318944701587441702585777887460438667087921984211024008084179913424805 59952031890338259208444449430019939413087362918682909458371814246604 1474891890274290168123721011378970382
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ExactMod165.residue167 23 (4264562531485133228164427250018555+1) (((23:ℕ)-1)*(23^23*23^3-6250)*480250763996501976790165756943041) 2684197587563127042494804485849055569522763597824691565216611029413978 114 1318944701587441702585777887460438667087921984211024008084179913424805
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · exact ExactMod165.period167 23 5163671832401413530934912305342730 (((23:ℕ)-1)*(23^23*23^3-6250)) 5589158391391290005883949079302973658 114
      (by decide) (by decide) (by decide)
  · change (23:ℕ)^(23+1)∣(23:ℕ)^(4264562531485133228164427250018555+1)
    exact pow_dvd_pow 23 (by decide)
  · decide

end PrimeImage155

namespace OMA.R_oeis_a177356_R98
open OMA.S_oeis_a177356 (rumorSeq)

/-- The selected slice may be paired with a common-layer geometric
cohort rather than the original missing large terminal states. The
checkpoint construction allows this cohort to be small relative to H. -/
private def CommonReturn161 (b h K:ℕ):Prop :=
  let H:=b^(h+1)*K
  ∃ N:ℕ,h ≤ N ∧ PrimeImage155.maximalGap161 b N   <   H ∧
    b^h*(H-PrimeImage155.maximalGap161 b N+N)  <  H ∧
    ((∀ m:ℕ,0  <  m→m ≤ h→∃ k,rumorSeq b (H+N)
      (b^m*(H-PrimeImage155.maximalGap161 b N+N-m)) k=0) ∨
      (h=b ∧ ∃ k,rumorSeq b (H+N)
        (b^b*(H-PrimeImage155.maximalGap161 b N+N-b)) k=0))

/-- Cofinal binary windows for which the single residual endpoint has
already been closed unconditionally by the three-step itinerary. -/
private def ClosedGrid163 (b h K:ℕ):Prop :=
  (b=2 ∧ h=2 ∧ ∃ l:ℕ,K=(2^(37+72*l+1)+(5*2^(37+72*l+1)+7)/27-(37+72*l))/8) ∨
    (b=3 ∧ h=3 ∧ ∃ l:ℕ,K=PrimeImage155.ternaryH163 (5446+7452*l)/81) ∨
    (b=5 ∧ h=5 ∧ ∃ l:ℕ,K=PrimeImage155.fiveGridH165 (15207588+30187500*l)/15625) ∨
    (b=7 ∧ h=7 ∧ ∃ l:ℕ,K=PrimeImage155.sevenH165 (45338285256528+58157606878798*l)/5764801)

private theorem closed_grid_hit163 (b h K y:ℕ)(hClosed:ClosedGrid163 b h K)
    (hy:y∈PrimeImage155.terminalGrid b h K)(hDef:0 < PrimeImage155.gridDeficit159 b h K y):
    ∃ k,rumorSeq b (b^(h+1)*K) y k=0:=by
  rcases hClosed with ⟨hb,hh,l,hK⟩|⟨hb,hh,l,hK⟩|⟨hb,hh,l,hK⟩|⟨hb,hh,l,hK⟩
  · subst b
    subst h
    subst K
    refine ⟨37+72*l+3,?_⟩
    norm_num
    exact PrimeImage155.binary_deficit_closed163 l y hy hDef
  · subst b
    subst h
    subst K
    refine ⟨5446+7452*l+2,?_⟩
    norm_num
    exact PrimeImage155.ternary_deficit_closed163 l y hy hDef
  · subst b
    subst h
    subst K
    refine ⟨15207588+30187500*l+2,?_⟩
    norm_num
    exact PrimeImage155.five_deficit165 l y hy hDef
  · subst b
    subst h
    subst K
    refine ⟨45338285256528+58157606878798*l+2,?_⟩
    norm_num
    exact PrimeImage155.seven_deficit165 l y hy hDef

private def AlignedTargets161 (b h K:ℕ):Prop :=
  (∀ t ∈ PrimeImage155.positiveGrid157 b h K,∃ k,rumorSeq b (b^(h+1)*K) t k=0) ∨
    ∃ v  <  b, (∀ t ∈ PrimeImage155.digitSlice159 b h K v,∃ k,
      rumorSeq b (b^(h+1)*K-h) (b*t) k=0) ∧
      ((∀ y ∈ PrimeImage155.sliceMissing159 b h K v,0   <   y→∃ k,rumorSeq b (b^(h+1)*K) y k=0) ∨
        CommonReturn161 b h K ∨ ClosedGrid163 b h K)

private theorem aligned_targets161 (b h K:ℕ) (hb:1   <   b) (hh:0   <   h) (hK:h ≤ K) (hd:b∣h)
    (ht:AlignedTargets161 b h K):∀ t ∈ PrimeImage155.positiveGrid157 b h K,
      ∃ k,rumorSeq b (b^(h+1)*K) t k=0 := by
  rcases ht with H|⟨v,hv,hSlice,hMissing⟩
  · exact H
  · apply PrimeImage155.slice_terminate159 b h K v hb hh hK hv hSlice
    rcases hMissing with H|⟨N,hN,hG,hSmall,hTerm⟩|hClosed
    · exact H
    · classical
      intro y hy hy0
      let H:=b^(h+1)*K
      obtain ⟨hGrid,hNot⟩:=Finset.mem_filter.mp hy
      have hDef:0   <   PrimeImage155.gridDeficit159 b h K y:=by
        by_contra hn
        exact hNot (PrimeImage155.saturated_slice159 b h K v y hb hh hK hv hGrid (by omega))
      have hReturn:∃ m:ℕ,0  <  m ∧ m ≤ h ∧ y=H-PrimeImage155.maximalGap161 b m ∧
          ∃ k,rumorSeq b (H+N) (b^m*(H-PrimeImage155.maximalGap161 b N+N-m)) k=0 := by
        rcases hTerm with all|⟨he,hk⟩
        · obtain ⟨m,hm,hmh,hEq⟩:=PrimeImage155.deficit_geometric161 b h K y hb hh hK hd hGrid hDef
          exact ⟨m,hm,hmh,hEq,all m hm hmh⟩
        · have hGrid':y ∈ PrimeImage155.terminalGrid b b K:=by simpa only[he] using hGrid
          have hDef':0  <  PrimeImage155.gridDeficit159 b b K y:=by simpa only[he] using hDef
          have E:=PrimeImage155.short_deficit_geometric161 b K y hb (by omega) hGrid' hDef'
          refine ⟨b,by omega,by omega,?_,hk⟩
          dsimp[H];rw[he];exact E
      obtain ⟨m,hm,hmh,hEq,k,hk⟩:=hReturn
      have hStep:=PrimeImage155.geometric_common161 b H h N m hb hm hmh hN hG hSmall
      have E:=PrimeImage155.shifted155 b H y N k
      change y=H-PrimeImage155.maximalGap161 b m at hEq
      rw[hEq,hStep,hk] at E
      rw[←hEq] at E
      exact ⟨N+k,E.symm⟩
    · classical
      intro y hy hy0
      obtain ⟨hGrid,hNot⟩:=Finset.mem_filter.mp hy
      have hDef:0 < PrimeImage155.gridDeficit159 b h K y:=by
        by_contra hn
        exact hNot (PrimeImage155.saturated_slice159 b h K v y hb hh hK hv hGrid (by omega))
      exact closed_grid_hit163 b h K y hClosed hGrid hDef

/-- The aligned alternative uses exact residue grids of arbitrary
length h divisible by b. Their actual cardinality for prime b is
K times the number of attainable weighted word residues. The new
slice option has an exact global bound on its missing endpoints. -/
private def AlignedOption (b L:ℕ):Prop :=
  ∃ h K:ℕ,0   <   h ∧ h ≤ K ∧ b∣h ∧ L+h+b ≤ b^(h+1)*K ∧ AlignedTargets161 b h K

/-- Only one earlier digit slice is needed at any of the cofinal
binary checkpoints. No missing endpoint hypothesis remains. -/
private def BinarySlice163 (L:ℕ):Prop :=
  ∃ l v:ℕ,L ≤ l ∧ v < 2 ∧
    let K:=(2^(37+72*l+1)+(5*2^(37+72*l+1)+7)/27-(37+72*l))/8
    ∀ t ∈ PrimeImage155.digitSlice159 2 2 K v,
      ∃ k,rumorSeq 2 (8*K-2) (2*t) k=0

private theorem binary_slice_aligned163 (L:ℕ)(h:BinarySlice163 L):AlignedOption 2 L:=by
  obtain ⟨l,v,hl,hv,hSlice⟩:=h
  let N:=37+72*l
  let Q:=2^(N+1)
  let S:=(5*Q+7)/27
  let H:=Q+S-N
  let K:=H/8
  change ∀ t ∈ PrimeImage155.digitSlice159 2 2 K v,∃ k,rumorSeq 2 (8*K-2) (2*t) k=0 at hSlice
  obtain ⟨hN,hK,hLate,hHK,hGap,hSmall,hHit⟩:=PrimeImage155.binary_checkpoint163 l
  change 2 ≤ K at hK
  change l+4 ≤ 8*K at hLate
  refine ⟨2,K,by decide,hK,dvd_refl 2,?_,Or.inr ⟨v,hv,?_,Or.inr (Or.inr (Or.inl ⟨rfl,rfl,l,rfl⟩))⟩⟩
  · norm_num
    omega
  · norm_num
    exact hSlice


private def TernarySlice163 (L:ℕ):Prop :=
  ∃ l v:ℕ,L ≤ l ∧ v < 3 ∧
    let K:=PrimeImage155.ternaryH163 (5446+7452*l)/81
    ∀ t ∈ PrimeImage155.digitSlice159 3 3 K v,
      ∃ k,rumorSeq 3 (81*K-3) (3*t) k=0

private theorem ternary_slice_aligned163 (L:ℕ)(h:TernarySlice163 L):AlignedOption 3 L:=by
  obtain ⟨l,v,hl,hv,hSlice⟩:=h
  let K:=PrimeImage155.ternaryH163 (5446+7452*l)/81
  change ∀ t ∈ PrimeImage155.digitSlice159 3 3 K v,∃ k,rumorSeq 3 (81*K-3) (3*t) k=0 at hSlice
  obtain ⟨hK,hLate,hHK,hHit⟩:=PrimeImage155.ternary_grid_closed163 l
  change 3 ≤ K at hK
  change l+6 ≤ 81*K at hLate
  refine ⟨3,K,by decide,hK,dvd_refl 3,?_,Or.inr ⟨v,hv,?_,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,l,rfl⟩)))⟩⟩
  · norm_num
    omega
  · norm_num
    exact hSlice

/-- For prime bases greater than 23 the original exceptional-layer obligation is
retained. In bases two, three, five and seven it can instead be supplied explicitly or by
one of the cofinal checkpoint families. -/
private def PrimeTargets163 (b L:ℕ):Prop :=
  ∃ H:ℕ,L ≤ H ∧ b < H ∧
    ((∀ t ∈ PrimeImage155.positiveTargets b H,∃ k,rumorSeq b H t k=0) ∨
      (PrimeBlock153.geo b b < H ∧ H%b=b-1 ∧
        (∀ t ∈ PrimeBlock153.positiveFull b H,∃ k,rumorSeq b H t k=0) ∧
        (23 < b ∨ ∃ k,rumorSeq b H (H-PrimeBlock153.geo b b) k=0)))

private def BinaryOddOption163 (L:ℕ):Prop :=
  ∃ l:ℕ,L ≤ l ∧ ∀ t ∈ PrimeBlock153.positiveFull 2 (PrimeImage155.oddH163 l),
    ∃ k,rumorSeq 2 (PrimeImage155.oddH163 l) t k=0

private theorem binary_odd_targets163 (L:ℕ)(h:BinaryOddOption163 L):PrimeTargets163 2 L:=by
  obtain ⟨l,hl,hFull⟩:=h
  obtain ⟨hLate,hSize,hMod,hHit⟩:=PrimeImage155.binary_odd_closed163 l
  have hGeo:PrimeBlock153.geo 2 2=6:=by decide
  refine ⟨PrimeImage155.oddH163 l,by omega,by omega,Or.inr ⟨by omega,by omega,hFull,Or.inr ?_⟩⟩
  exact ⟨15+12*l+2,by rw[hGeo];exact hHit⟩

private def TernaryPrimeOption163 (L:ℕ):Prop :=
  ∃ l:ℕ,L ≤ l ∧ ∀ t ∈ PrimeBlock153.positiveFull 3 (PrimeImage155.ternaryH163 (110+276*l)),
    ∃ k,rumorSeq 3 (PrimeImage155.ternaryH163 (110+276*l)) t k=0

private theorem ternary_prime_targets163 (L:ℕ)(h:TernaryPrimeOption163 L):PrimeTargets163 3 L:=by
  obtain ⟨l,hl,hFull⟩:=h
  obtain ⟨hLate,hSize,hMod,hHit⟩:=PrimeImage155.ternary_odd_closed163 l
  let H:=PrimeImage155.ternaryH163 (110+276*l)
  change l+6 ≤ H at hLate
  change 39 < H at hSize
  change H%3=2 at hMod
  change rumorSeq 3 H (H-39) (110+276*l+2)=0 at hHit
  have hGeo:PrimeBlock153.geo 3 3=39:=by decide
  refine ⟨H,by omega,by omega,Or.inr ⟨by omega,by omega,hFull,Or.inr ?_⟩⟩
  exact ⟨110+276*l+2,by rw[hGeo];exact hHit⟩

private def FiveSlice165 (L:ℕ):Prop :=
  ∃ l v:ℕ,L ≤ l ∧ v < 5 ∧
    let K:=PrimeImage155.fiveGridH165 (15207588+30187500*l)/15625
    ∀ t ∈ PrimeImage155.digitSlice159 5 5 K v,
      ∃ k,rumorSeq 5 (15625*K-5) (5*t) k=0

private theorem five_slice_aligned165 (L:ℕ)(h:FiveSlice165 L):AlignedOption 5 L:=by
  obtain ⟨l,v,hl,hv,hSlice⟩:=h
  let K:=PrimeImage155.fiveGridH165 (15207588+30187500*l)/15625
  obtain ⟨hK,hLate,hHK,hHit⟩:=PrimeImage155.five_grid165 l
  change 5 ≤ K at hK
  change l+10 ≤ 15625*K at hLate
  refine ⟨5,K,by decide,hK,dvd_refl 5,?_,Or.inr ⟨v,hv,?_,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,l,rfl⟩))))⟩⟩
  · norm_num
    omega
  · norm_num
    exact hSlice

private def SevenSlice165 (L:ℕ):Prop :=
  ∃ l v:ℕ,L ≤ l ∧ v < 7 ∧
    let K:=PrimeImage155.sevenH165 (45338285256528+58157606878798*l)/5764801
    ∀ t ∈ PrimeImage155.digitSlice159 7 7 K v,
      ∃ k,rumorSeq 7 (5764801*K-7) (7*t) k=0

private theorem seven_slice_aligned165 (L:ℕ)(h:SevenSlice165 L):AlignedOption 7 L:=by
  obtain ⟨l,v,hl,hv,hSlice⟩:=h
  let K:=PrimeImage155.sevenH165 (45338285256528+58157606878798*l)/5764801
  obtain ⟨hK,hLate,hHK,hHit⟩:=PrimeImage155.seven_grid165 l
  change 7 ≤ K at hK
  change l+14 ≤ 5764801*K at hLate
  refine ⟨7,K,by decide,hK,dvd_refl 7,?_,Or.inr ⟨v,hv,?_,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,l,rfl⟩)))))⟩⟩
  · norm_num
    omega
  · norm_num
    exact hSlice

private def FivePrimeOption165 (L:ℕ):Prop :=
  ∃ l:ℕ,L ≤ l ∧ ∀ t ∈ PrimeBlock153.positiveFull 5 (PrimeImage155.fiveH165 (28044+37980*l)),
    ∃ k,rumorSeq 5 (PrimeImage155.fiveH165 (28044+37980*l)) t k=0

private theorem five_prime_targets165 (L:ℕ)(h:FivePrimeOption165 L):PrimeTargets163 5 L:=by
  obtain ⟨l,hl,hFull⟩:=h
  obtain ⟨hLate,hSize,hMod,hHit⟩:=PrimeImage155.five_prime165 l
  let H:=PrimeImage155.fiveH165 (28044+37980*l)
  change l+10 ≤ H at hLate
  change 3905 < H at hSize
  change H%5=4 at hMod
  change rumorSeq 5 H (H-3905) (28044+37980*l+2)=0 at hHit
  have hGeo:PrimeBlock153.geo 5 5=3905:=by decide
  refine ⟨H,by omega,by omega,Or.inr ⟨by omega,by omega,hFull,Or.inr ?_⟩⟩
  exact ⟨28044+37980*l+2,by rw[hGeo];exact hHit⟩

private def SevenPrimeOption165 (L:ℕ):Prop :=
  ∃ l:ℕ,L ≤ l ∧ ∀ t ∈ PrimeBlock153.positiveFull 7 (PrimeImage155.sevenH165 (66246718+70618786*l)),
    ∃ k,rumorSeq 7 (PrimeImage155.sevenH165 (66246718+70618786*l)) t k=0

private theorem seven_prime_targets165 (L:ℕ)(h:SevenPrimeOption165 L):PrimeTargets163 7 L:=by
  obtain ⟨l,hl,hFull⟩:=h
  obtain ⟨hLate,hSize,hMod,hHit⟩:=PrimeImage155.seven_prime165 l
  let H:=PrimeImage155.sevenH165 (66246718+70618786*l)
  change l+14 ≤ H at hLate
  change 960799 < H at hSize
  change H%7=6 at hMod
  change rumorSeq 7 H (H-960799) (66246718+70618786*l+2)=0 at hHit
  have hGeo:PrimeBlock153.geo 7 7=960799:=by decide
  refine ⟨H,by omega,by omega,Or.inr ⟨by omega,by omega,hFull,Or.inr ?_⟩⟩
  exact ⟨66246718+70618786*l+2,by rw[hGeo];exact hHit⟩

/-- The selected-slice condition is restricted to the cofinal class of
short grids whose missing endpoints already have an extinction proof.
For bases 6,8,9,10,11, `new_cofinal_grids167` supplies arbitrarily late
members of this class without assuming any target termination. -/
private def ShortGridSlice167 (b L:ℕ):Prop :=
  ∃ K v:ℕ,b ≤ K ∧ L+2*b ≤ b^(b+1)*K ∧ v < b ∧
    (∀ y∈PrimeImage155.terminalGrid b b K,0 < PrimeImage155.gridDeficit159 b b K y→
      ∃ k,rumorSeq b (b^(b+1)*K) y k=0) ∧
    (∀ t∈PrimeImage155.digitSlice159 b b K v,
      ∃ k,rumorSeq b (b^(b+1)*K-b) (b*t) k=0)

private theorem new_grid_slice167 (b L:ℕ)(hb:1 < b)(h:ShortGridSlice167 b L):AlignedOption b L:=by
  obtain ⟨K,v,hK,hLate,hv,hClosed,hSlice⟩:=h
  refine ⟨b,K,by omega,hK,dvd_refl b,by omega,Or.inr ⟨v,hv,hSlice,Or.inl ?_⟩⟩
  classical
  intro y hy hy0
  obtain ⟨hGrid,hNot⟩:=Finset.mem_filter.mp hy
  have hDef:0 < PrimeImage155.gridDeficit159 b b K y:=by
    by_contra hn
    exact hNot (PrimeImage155.saturated_slice159 b b K v y hb (by omega) hK hv hGrid (by omega))
  exact hClosed y hGrid hDef

/-- The prime-geometric option for eleven has a cofinal certified class,
so only the positive full-fiber targets at one member remain. -/
private def ElevenPrimeOption167 (L:ℕ):Prop :=
  ∃ H:ℕ,L ≤ H ∧ 11+PrimeBlock153.geo 11 11 < H ∧ H%11=10 ∧
    (∃ k,rumorSeq 11 H (H-PrimeBlock153.geo 11 11) k=0) ∧
    (∀ t∈PrimeBlock153.positiveFull 11 H,∃ k,rumorSeq 11 H t k=0)

theorem eleven_odd_cofinal167 (L:ℕ):
    ∃ H:ℕ,L ≤ H ∧ 11+PrimeBlock153.geo 11 11 < H ∧ H%11=10 ∧
      ∃ k,rumorSeq 11 H (H-PrimeBlock153.geo 11 11) k=0:=by
  obtain ⟨H,hL,hSize,hMod,k,hk⟩:=PrimeImage155.cofinal_11_10_167 L
  have hGeo:PrimeBlock153.geo 11 11=PrimeImage155.maximalGap161 11 11:=by decide
  have E:11∣3138428376721:=by decide
  have hR:=Nat.mod_mod_of_dvd H E
  change H%3138428376721=10%3138428376721 at hMod
  rw[show 10%3138428376721=10 by decide] at hMod
  rw[hMod,show 10%11=10 by decide] at hR
  refine ⟨H,hL,by rwa[hGeo],hR.symm,k,?_⟩
  rwa[hGeo]

private theorem eleven_prime_targets167 (L:ℕ)(h:ElevenPrimeOption167 L):PrimeTargets163 11 L:=by
  obtain ⟨H,hL,hSize,hMod,hExc,hFull⟩:=h
  exact ⟨H,hL,by omega,Or.inr ⟨by omega,by omega,hFull,Or.inr hExc⟩⟩

/-- The prime-geometric option for thirteen has a cofinal certified class,
so only the positive full-fiber targets at one member remain. -/
private def ThirteenPrimeOption171 (L:ℕ):Prop :=
  ∃ H:ℕ,L ≤ H ∧ 13+PrimeBlock153.geo 13 13 < H ∧ H%13=12 ∧
    (∃ k,rumorSeq 13 H (H-PrimeBlock153.geo 13 13) k=0) ∧
    (∀ t∈PrimeBlock153.positiveFull 13 H,∃ k,rumorSeq 13 H t k=0)

theorem thirteen_odd_cofinal171 (L:ℕ):
    ∃ H:ℕ,L ≤ H ∧ 13+PrimeBlock153.geo 13 13 < H ∧ H%13=12 ∧
      ∃ k,rumorSeq 13 H (H-PrimeBlock153.geo 13 13) k=0:=by
  obtain ⟨H,hL,hSize,hMod,k,hk⟩:=PrimeImage155.cofinal_all_13_171 12 L
  have hGeo:PrimeBlock153.geo 13 13=PrimeImage155.maximalGap161 13 13:=by decide
  have E:13∣3937376385699289:=by decide
  have hR:=Nat.mod_mod_of_dvd H E
  change H%3937376385699289 = 12%3937376385699289 at hMod
  rw[show 12%3937376385699289=12 by decide] at hMod
  rw[hMod,show 12%13=12 by decide] at hR
  refine ⟨H,hL,by rwa[hGeo],hR.symm,k,?_⟩
  rwa[hGeo]

private theorem thirteen_prime_targets171 (L:ℕ)(h:ThirteenPrimeOption171 L):PrimeTargets163 13 L:=by
  obtain ⟨H,hL,hSize,hMod,hExc,hFull⟩:=h
  exact ⟨H,hL,by omega,Or.inr ⟨by omega,by omega,hFull,Or.inr hExc⟩⟩


private theorem geo_gap173 (b j:ℕ):PrimeBlock153.geo b j=PrimeImage155.maximalGap161 b j:=by
  induction j with
  | zero=>rfl
  | succ j ih=>simp only[PrimeBlock153.geo,PrimeImage155.maximalGap161,ih]

/-- A single aligned positive-full residue family suffices at the newly
certified bases. No exceptional target is assumed for that family. -/
private def NewPrimeFiber173 (b L:ℕ):Prop :=
  ∃ u:ℕ,u%b=b-1 ∧ ∀ H≥L,b+PrimeBlock153.geo b b < H→H≡u [MOD b^(b+1)]→
    ∀ y∈PrimeBlock153.positiveFull b H,∃ k,rumorSeq b H y k=0

private theorem new_prime_fiber173 (b L:ℕ)(hb:b=17 ∨ b=19 ∨ b=23)(h:NewPrimeFiber173 b L):PrimeTargets163 b L:=by
  obtain ⟨u,hu,hFull⟩:=h
  have E:∃ H:ℕ,L≤H ∧ b+PrimeImage155.maximalGap161 b b < H ∧ H≡u [MOD b^(b+1)] ∧
      ∃ k,rumorSeq b H (H-PrimeImage155.maximalGap161 b b) k=0:=by
    rcases hb with h17|h19|h23
    · subst b; exact PrimeImage155.cofinal_all_17_173 u L
    · subst b; exact PrimeImage155.cofinal_all_19_173 u L
    · subst b; exact PrimeImage155.cofinal_all_23_173 u L
  obtain ⟨H,hL,hSize,hMod,k,hk⟩:=E
  have hB:b∣b^(b+1):=dvd_pow_self b (by omega)
  have hR:=Nat.mod_mod_of_dvd H hB
  have hU:=Nat.mod_mod_of_dvd u hB
  change H%b^(b+1)=u%b^(b+1) at hMod
  rw[hMod,hU,hu] at hR
  have hG:=geo_gap173 b b
  have hLate:b+PrimeBlock153.geo b b < H:=by rwa[hG]
  refine ⟨H,hL,by omega,Or.inr ⟨by omega,hR.symm,hFull H hL hLate hMod,Or.inr ⟨k,?_⟩⟩⟩
  rwa[hG]

/-- An arbitrary stable certificate with a compatible alignment allows the
same full-fiber goal to be posed on one general congruence class. -/
private def StablePrimeOption173 (b L:ℕ):Prop :=
  ∃ t a N S T P u:ℕ,
    0<T ∧ 0<P ∧ 0<a ∧ a<b^t ∧ b≤N ∧ b∣P ∧ u%b=b-1 ∧
    (b^b*b^t-a)*S=a*(PrimeImage155.maximalGap161 b N+b)+PrimeImage155.wordOffset171 b t a ∧
    b^(N+1+T)≡b^(N+1) [MOD ((b-1)*(b^b*b^t-a))*P] ∧
    N≡PrimeImage155.maximalGap161 b N+b+S+(P-u%P) [MOD Nat.gcd T P] ∧
    (∀ H≥L,b+PrimeBlock153.geo b b < H→H≡u [MOD P]→
      ∀ y∈PrimeBlock153.positiveFull b H,∃ k,rumorSeq b H y k=0)

private theorem stable_prime_option173 (b L:ℕ)(hb:1<b)(h:StablePrimeOption173 b L):PrimeTargets163 b L:=by
  obtain ⟨t,a,N,S,T,P,u,hT,hP,ha,hA,hN,hBP,hu,hSeed,hStable,hCompat,hFull⟩:=h
  obtain ⟨H,hL,hSize,hMod,k,hk⟩:=PrimeImage155.cofinal_stable173 b t a N S T P u L hb hT hP ha hA hN hSeed hStable hCompat
  have hR:=Nat.mod_mod_of_dvd H hBP
  have hU:=Nat.mod_mod_of_dvd u hBP
  change H%P=u%P at hMod
  rw[hMod,hU,hu] at hR
  have hG:=geo_gap173 b b
  have hLate:b+PrimeBlock153.geo b b < H:=by rwa[hG]
  refine ⟨H,hL,by omega,Or.inr ⟨by omega,hR.symm,hFull H hL hLate hMod,Or.inr ⟨k,?_⟩⟩⟩
  rwa[hG]

/-- At each prime base choose arbitrarily late checkpoint targets.
At the certified prime bases through 23 the residual obligation is removed on the explicit
cofinal even or odd families, leaving only the earlier slice or
full-fiber target termination. -/
def H1 : Prop :=
  ∀ b L:ℕ,b.Prime→
    PrimeTargets163 b L ∨ AlignedOption b L ∨
      (b=2 ∧ (BinarySlice163 L ∨ BinaryOddOption163 L)) ∨
      (b=3 ∧ (TernarySlice163 L ∨ TernaryPrimeOption163 L)) ∨
      (b=5 ∧ (FiveSlice165 L ∨ FivePrimeOption165 L)) ∨
      (b=7 ∧ (SevenSlice165 L ∨ SevenPrimeOption165 L)) ∨
      (b=11 ∧ (ShortGridSlice167 b L ∨ ElevenPrimeOption167 L)) ∨
      (b=13 ∧ (ShortGridSlice167 b L ∨ ThirteenPrimeOption171 L)) ∨
      ((b=17 ∨ b=19 ∨ b=23) ∧ NewPrimeFiber173 b L) ∨ StablePrimeOption173 b L

/-- The exceptional geometric terminal state need only be addressed
for prime bases greater than 23. -/
def H2 : Prop :=
  ∀ b:ℕ,b.Prime→23 < b→∃ L:ℕ,∀ H≥L,PrimeBlock153.geo b b < H→H%b=b-1→
    ∃ k,rumorSeq b H (H-PrimeBlock153.geo b b) k=0


/-- For composite bases the aligned residue grid is a valid upper
bound on the target set, along with the prior shorter-window option. -/
def H3 : Prop :=
  ∀ b L:ℕ,1  <  b→¬b.Prime→
    (∃ H:ℕ,L ≤ H ∧ b  <  H ∧
      ∀ t ∈ PrimeImage155.positiveTargets b H,∃ k,rumorSeq b H t k=0) ∨ AlignedOption b L ∨ ShortGridSlice167 b L

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a177356.main := by
  intro h1 h2 h3 b n z0 hb hn
  by_cases hp:b.Prime
  · have hExist:∃ L:ℕ,∀ H≥L,PrimeBlock153.geo b b < H→H%b=b-1→
        23 < b→∃ k,rumorSeq b H (H-PrimeBlock153.geo b b) k=0:=by
      by_cases he:23 < b
      · obtain ⟨L,hL⟩:=h2 b hp he
        exact ⟨L,fun H hH hSize hMod _=>hL H hH hSize hMod⟩
      · exact ⟨0,fun _ _ _ _ hne=>False.elim (he hne)⟩
    obtain ⟨L,hL⟩:=hExist
    have hChoice:=h1 b (max L (n+b+1)) hp
    have hChoice' : PrimeTargets163 b (max L (n+b+1)) ∨ AlignedOption b (max L (n+b+1)) := by
      rcases hChoice with H|H|⟨he,hBin|hOdd⟩|⟨he,hTer|hTerOdd⟩|⟨he,hFive|hFiveOdd⟩|⟨he,hSeven|hSevenOdd⟩|⟨he,hEleven|hElevenOdd⟩|⟨he,hThirteen|hThirteenOdd⟩|⟨hBases,hFiber⟩|hStable
      · exact Or.inl H
      · exact Or.inr H
      · subst b
        exact Or.inr (binary_slice_aligned163 _ hBin)
      · subst b
        exact Or.inl (binary_odd_targets163 _ hOdd)
      · subst b
        exact Or.inr (ternary_slice_aligned163 _ hTer)
      · subst b
        exact Or.inl (ternary_prime_targets163 _ hTerOdd)
      · subst b
        exact Or.inr (five_slice_aligned165 _ hFive)
      · subst b
        exact Or.inl (five_prime_targets165 _ hFiveOdd)
      · subst b
        exact Or.inr (seven_slice_aligned165 _ hSeven)
      · subst b
        exact Or.inl (seven_prime_targets165 _ hSevenOdd)
      · subst b
        exact Or.inr (new_grid_slice167 11 _ (by decide) hEleven)
      · subst b
        exact Or.inl (eleven_prime_targets167 _ hElevenOdd)
      · subst b
        exact Or.inr (new_grid_slice167 13 _ (by decide) hThirteen)
      · subst b
        exact Or.inl (thirteen_prime_targets171 _ hThirteenOdd)
      · exact Or.inl (new_prime_fiber173 b _ hBases hFiber)
      · exact Or.inl (stable_prime_option173 b _ hp.one_lt hStable)
    rcases hChoice' with ⟨H,hH,_,hCases⟩|⟨h,K,hh,hK,hd,hLate,hTarget⟩
    · have HN:n+b+1 ≤ H:=(le_max_right L (n+b+1)).trans hH
      have HL:L ≤ H:=(le_max_left L (n+b+1)).trans hH
      rcases hCases with hTargets|⟨hSize,hAlign,hFull,hExc⟩
      · exact PrimeImage155.targets_terminate b n z0 H hn HN hTargets
      · let t:=rumorSeq b n z0 (H-n)
        have E:n+(H-n)=H:=by omega
        have P:∀ k,rumorSeq b H t k=rumorSeq b n z0 (H-n+k):=by
          intro k
          have Q:=PrimeBlock153.shifted b n z0 (H-n) k
          rw[E] at Q
          exact Q
        rcases PrimeBlock153.aligned_orbit b n z0 H hp hn hSize hAlign HN with h|h|h
        · exact ⟨H-n,h⟩
        · obtain ⟨k,hk⟩:=hFull t h
          exact ⟨H-n+k,(P k).symm.trans hk⟩
        · have hTerm:∃ k,rumorSeq b H (H-PrimeBlock153.geo b b) k=0:=by
            rcases hExc with hb2|hYes
            · exact hL H HL hSize hAlign hb2
            · exact hYes
          obtain ⟨k,hk⟩:=hTerm
          change t=H-PrimeBlock153.geo b b at h
          rw[←h] at hk
          exact ⟨H-n+k,(P k).symm.trans hk⟩
    · exact PrimeImage155.grid_terminate157 b n z0 h K hb hn hh hK hd
        (by have J:=le_max_right L (n+b+1);omega) (aligned_targets161 b h K hb hh hK hd hTarget)
  · rcases h3 b (n+b+1) hb hp with ⟨H,hH,_,hTargets⟩|hAligned|hSlice
    · exact PrimeImage155.targets_terminate b n z0 H hn hH hTargets
    · obtain ⟨h,K,hh,hK,hd,hLate,hTarget⟩:=hAligned
      exact PrimeImage155.grid_terminate157 b n z0 h K hb hn hh hK hd (by omega) (aligned_targets161 b h K hb hh hK hd hTarget)
    · obtain ⟨h,K,hh,hK,hd,hLate,hTarget⟩:=new_grid_slice167 b (n+b+1) hb hSlice
      exact PrimeImage155.grid_terminate157 b n z0 h K hb hn hh hK hd (by omega) (aligned_targets161 b h K hb hh hK hd hTarget)

end OMA.R_oeis_a177356_R98


