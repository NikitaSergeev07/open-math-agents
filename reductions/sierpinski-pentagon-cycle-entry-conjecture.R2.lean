import OMAStatements.S_sierpinski_pentagon_cycle_entry_conjecture
/-
Quantitative all-depth descent obstruction for the Sierpinski pentagon map.
Source Ilakkuvaselvi Manoharan, Twelve Fractal-Inspired Collatz-Type Maps (2026), DOI 10.5281/zenodo.25028717.
Credit @PaulClark4AWC for R1 #355088 and its seventeen residue classes; @NikitaSergeev07 for the exact coefficient first moment and quantitative bound.
The finite stopping-time argument is in the spirit of Terras/Everett; no claim to a new general Collatz density theorem. Universal cycle entry remains open.
-/
open scoped BigOperators
open Function
namespace Pentagon189

open OMA.S_sierpinski_pentagon_cycle_entry_conjecture

private def slope (n : ℕ) : ℕ := a ⟨n % 5, Nat.mod_lt n (by decide)⟩

private theorem slope_mod (n : ℕ) : slope n = slope (n % 5) := by
  simp [slope]

private theorem slope_cases (n : ℕ) : slope n = 1 ∨ slope n = 3 ∨ slope n = 9 := by
  rw [slope_mod n]
  have h := Nat.mod_lt n (by decide : 0 < 5)
  interval_cases (n % 5) <;> decide

private theorem slope_le (n : ℕ) : slope n ≤ 9 := by
  rcases slope_cases n with h|h|h <;> omega

private theorem slope_not_dvd (n : ℕ) : ¬ 5 ∣ slope n := by
  rcases slope_cases n with h|h|h <;> rw [h] <;> decide

private theorem T_shift (n q : ℕ) : T (n + 5*q) = T n + slope n*q := by
  have hm : (n+5*q)%5=n%5 := by omega
  have hd : (n+5*q)/5=n/5+q := by omega
  simp only [T, hm, hd, slope]
  ring

private theorem slope_shift (n q : ℕ) : slope (n+5*q)=slope n := by
  unfold slope
  have hm : (n+5*q)%5=n%5 := by omega
  simp only [hm]

private def coeff : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n => slope n * coeff k (T n)

theorem coeff_last (k n : ℕ) : coeff (k+1) n = coeff k n * slope (T^[k] n) := by
  induction k generalizing n with
  | zero => simp [coeff]
  | succ k ih =>
    rw [coeff, ih, Function.iterate_succ_apply, coeff]
    ring

theorem coeff_not_dvd (k n : ℕ) : ¬ 5 ∣ coeff k n := by
  induction k generalizing n with
  | zero => norm_num [coeff]
  | succ k ih =>
    rw [coeff]
    intro h
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp h with h | h
    · exact slope_not_dvd n h
    · exact ih _ h

/-- All base-five residue cylinders have exactly affine iterates. -/
theorem affine_cylinder (k n q : ℕ) :
    T^[k] (n+5^k*q) = T^[k] n + coeff k n*q ∧
    coeff k (n+5^k*q)=coeff k n := by
  induction k generalizing n q with
  | zero => simp [coeff]
  | succ k ih =>
    have E : n+5^(k+1)*q=n+5*(5^k*q) := by rw [pow_succ]; ring
    rw [E, Function.iterate_succ_apply, Function.iterate_succ_apply,
      T_shift, coeff, coeff, slope_shift]
    have F : T n+slope n*(5^k*q)=T n+5^k*(slope n*q) := by ring
    rw [F]
    obtain ⟨hT,hC⟩ := ih (T n) (slope n*q)
    rw [hT]
    constructor
    · ring
    · rw [T_shift,F,hC]

private theorem T_bound (n : ℕ) : 5*T n ≤ slope n*n+45 := by
  let r := n%5
  let q := n/5
  have E : n=5*q+r := by dsimp [r,q]; omega
  have hB : b ⟨r, Nat.mod_lt n (by decide)⟩ ≤ 9 :=
    (show ∀ i : Fin 5, b i ≤ 9 by decide) _
  have F : T n = slope n*q+b ⟨r, Nat.mod_lt n (by decide)⟩ := rfl
  rw [F]
  have hN := congrArg (fun x : ℕ => slope n*x) E
  nlinarith only[hN,hB,Nat.zero_le (slope n*r)]

/-- Explicit intercept bound, sufficient for a uniform finite counting estimate. -/
theorem iterate_bound (k n : ℕ) : 5^k * T^[k] n ≤ coeff k n*n+45*10^k := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_last, pow_succ, pow_succ]
    have h := Nat.mul_le_mul_right (5^k) (T_bound (T^[k] n))
    have hj := Nat.mul_le_mul_left (slope (T^[k] n)) ih
    have hl := Nat.mul_le_mul_right (45*10^k) (slope_le (T^[k] n))
    have he : 5^k ≤ 10^k := Nat.pow_le_pow_left (by decide) _
    nlinarith only [h,hj,hl,he]

/-- Every large starting value which does not descend by step k has
a coefficient at least half the denominator 5^k. -/
theorem large_no_descent (k n : ℕ) (hn : 90*2^k < n) (h : n ≤ T^[k] n) :
    5^k ≤ 2*coeff k n := by
  have B := iterate_bound k n
  have C := Nat.mul_le_mul_left (5^k) h
  have E : 10^k=5^k*2^k := by rw [←mul_pow]; norm_num
  rw [E] at B
  by_contra! hC
  have hP : (2*coeff k n)*n < 5^k*n := Nat.mul_lt_mul_of_pos_right hC (by omega)
  have hQ : 5^k*(90*2^k) < 5^k*n := Nat.mul_lt_mul_of_pos_left hn (by positivity)
  nlinarith only[B,C,hP,hQ]
/-- Sampling one full cylinder at each of its five lifts visits
each next residue exactly once, since the current coefficient is coprime to five. -/
private theorem slope_sum5 (c d : ℕ) (h : ¬ 5 ∣ d) :
    (∑ j ∈ Finset.range 5, slope (c+d*j)) = 17 := by
  let c0 : Fin 5 := ⟨c%5, Nat.mod_lt c (by decide)⟩
  let d0 : Fin 5 := ⟨d%5, Nat.mod_lt d (by decide)⟩
  have hd0 : d0.val ≠ 0 := by
    intro hz
    exact h (Nat.dvd_of_mod_eq_zero hz)
  have hc : ∀ x y : Fin 5, y.val ≠ 0 →
      (∑ j ∈ Finset.range 5, slope (x.val+y.val*j)) = 17 := by decide
  calc
    _ = ∑ j ∈ Finset.range 5, slope (c0.val+d0.val*j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [slope_mod (c+d*j), slope_mod (c0.val+d0.val*j)]
      congr 1
      dsimp [c0,d0]
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    _ = 17 := hc c0 d0 hd0

private theorem sum_lift (k n : ℕ) :
    (∑ j ∈ Finset.range 5, coeff (k+1) (n+5^k*j)) = coeff k n*17 := by
  calc
    _ = ∑ j ∈ Finset.range 5, coeff k n * slope (T^[k] n + coeff k n*j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [coeff_last, (affine_cylinder k n j).1, (affine_cylinder k n j).2]
    _ = _ := by
      rw [←Finset.mul_sum,slope_sum5 _ _ (coeff_not_dvd k n)]

private theorem sum_range_block (M : ℕ) (hM : 0 < M) (f : ℕ → ℕ) :
    (∑ n ∈ Finset.range (M*5), f n) =
    ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range 5, f (r+M*j) := by
  rw [←Finset.sum_product (Finset.range M) (Finset.range 5) (fun p : ℕ×ℕ => f (p.1+M*p.2))]
  apply Finset.sum_bij'
    (fun n _ => (n%M,n/M))
    (fun p _ => p.1+M*p.2)
  · intro n hn
    rw [Finset.mem_product,Finset.mem_range,Finset.mem_range]
    exact ⟨Nat.mod_lt n hM,(Nat.div_lt_iff_lt_mul hM).mpr (by simpa [mul_comm] using Finset.mem_range.mp hn)⟩
  · intro p hp
    obtain ⟨hr,hj⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at hr hj ⊢
    have H := Nat.mul_le_mul_left M (show p.2+1 ≤ 5 by omega)
    rw [mul_add,mul_one] at H
    omega
  · intro n hn
    exact Nat.mod_add_div n M
  · intro p hp
    obtain ⟨hr,hj⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at hr hj
    apply Prod.ext
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · simp [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hr]
  · intro n hn
    rw [Nat.mod_add_div]

/-- Exact first moment of the affine coefficient over *all* cylinders
at arbitrary depth, not just a finite enumeration of residue classes. -/
theorem sum_coeff (k : ℕ) :
    (∑ n ∈ Finset.range (5^k), coeff k n) = 17^k := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    rw [pow_succ, sum_range_block _ (by positivity)]
    simp_rw [sum_lift]
    rw [←Finset.sum_mul, ih, pow_succ]

private def badCount (k : ℕ) : ℕ :=
  ((Finset.range (5^k)).filter (fun n => n ≤ T^[k] n)).card

/-- Explicit sublinear upper bound for starting values whose kth iterate
has not fallen below the start. In particular every never-descending
starting value is counted. -/
theorem quantitative_filter (k : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ n : ℕ, P n → 90*2^k < n → 5^k ≤ 2*coeff k n) :
    5^k * ((Finset.range (5^k)).filter P).card ≤ 5^k*(90*2^k+1)+2*17^k := by
  let U := Finset.range (5^k)
  let B := U.filter P
  let L := B.filter (fun n => 90*2^k < n)
  let S := B.filter (fun n => ¬90*2^k < n)
  have hSL : S.card ≤ 90*2^k+1 := by
    calc
      S.card ≤ (Finset.range (90*2^k+1)).card := by
        apply Finset.card_le_card
        intro n hn
        exact Finset.mem_range.mpr (by have H := (Finset.mem_filter.mp hn).2; omega)
      _ = _ := Finset.card_range _
  have hL : 5^k*L.card ≤ 2*17^k := by
    have hSub : L⊆U := fun n hn => (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    calc
      _ = ∑ n ∈ L, 5^k := by simp [Nat.mul_comm]
      _ ≤ ∑ n ∈ L, 2*coeff k n := by
        apply Finset.sum_le_sum
        intro n hn
        have h1 := (Finset.mem_filter.mp hn).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
        exact hP n h2 h1
      _ ≤ ∑ n ∈ U, 2*coeff k n := Finset.sum_le_sum_of_subset_of_nonneg hSub (by intro n hn hnot; exact Nat.zero_le _)
      _ = _ := by rw [←Finset.mul_sum]; dsimp [U]; rw [sum_coeff]
  have hSplit : L.card+S.card=B.card := Finset.card_filter_add_card_filter_not (s:=B) _
  change 5^k*B.card ≤ _
  rw [←hSplit,mul_add]
  exact Nat.add_le_add hL (Nat.mul_le_mul_left _ hSL) |>.trans_eq (Nat.add_comm _ _)

/-- The kth iterate, regardless of earlier descent, can remain above its
start for at most a sublinear number of starts below 5^k. -/
theorem quantitative_descent (k : ℕ) :
    5^k * badCount k ≤ 5^k*(90*2^k+1)+2*17^k :=
  quantitative_filter k (fun n => n ≤ T^[k] n) (fun n h hn => large_no_descent k n hn h)
/-- For any starting value that never descends, the first-moment obstruction
must hold at every depth for which the explicit intercept is still small. -/
private def HighSlope (n : ℕ) : Prop :=
  ∀ k : ℕ, 90*2^k < n → 5^k ≤ 2*coeff k n

theorem no_descent_high (n : ℕ) (h : ∀ k : ℕ, n ≤ T^[k] n) : HighSlope n := by
  intro k hk
  exact large_no_descent k n hk (h k)


/-- The residual high-coefficient test is itself finite and decidable at
any given n: once k ≥ n, the intercept threshold is already larger. -/
theorem highSlope_finite (n : ℕ) : HighSlope n ↔
    ∀ k ≤ n, 90*2^k < n → 5^k ≤ 2*coeff k n := by
  constructor
  · intro h k hk; exact h k
  · intro h k hk
    have H : k ≤ n := by
      by_contra! hkn
      have E : n < 2^k := by
        have L : k < 2^k := Nat.lt_two_pow_self
        omega
      omega
    exact h k H hk

private noncomputable def highCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter HighSlope).card

/-- The explicit necessary test defining the remaining hypotheses has
zero-density support, not merely the actual never-descending starts. -/
theorem high_count_bound (N k : ℕ) (hN : N ≤ 5^k) :
    5^k * highCount N ≤ 5^k*(90*2^k+1)+2*17^k := by
  classical
  have H : highCount N ≤ highCount (5^k) := by
    unfold highCount
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hn1).trans_le hN),hn2⟩
  exact (Nat.mul_le_mul_left _ H).trans (quantitative_filter k HighSlope (fun n hn => hn k))

/-- All never-descending starts up to the specified threshold are counted
by the explicit upper bound (the property uses every depth). -/
private noncomputable def exceptionalCount (N : ℕ) : ℕ := by
  classical
  exact (Finset.range N |>.filter (fun n => ∀ k : ℕ, n ≤ T^[k] n)).card

theorem exceptional_count_bound (N k : ℕ) (hN : N ≤ 5^k) :
    5^k * exceptionalCount N ≤ 5^k*(90*2^k+1)+2*17^k := by
  classical
  have H : exceptionalCount N ≤ badCount k := by
    unfold exceptionalCount badCount
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hn1).trans_le hN),hn2 k⟩
  exact (Nat.mul_le_mul_left _ H).trans (quantitative_descent k)

/-- Quantitatively, the exceptional fraction along whole powers of five
vanishes; the finite integer bound above also applies to every partial block. -/
theorem rare_highSlope :
    Filter.Tendsto (fun k : ℕ => (highCount (5^k) : ℝ) / (5:ℝ)^k)
      Filter.atTop (nhds 0) := by
  have hLim1 : Filter.Tendsto (fun k : ℕ => (2/5:ℝ)^k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hLim2 : Filter.Tendsto (fun k : ℕ => (1/5:ℝ)^k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hLim3 : Filter.Tendsto (fun k : ℕ => (17/25:ℝ)^k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hLim : Filter.Tendsto (fun k : ℕ => 90*(2/5:ℝ)^k+(1/5:ℝ)^k+2*(17/25:ℝ)^k)
      Filter.atTop (nhds 0) := by
    simpa using ((hLim1.const_mul 90).add hLim2).add (hLim3.const_mul 2)
  apply squeeze_zero (fun k => by positivity) _ hLim
  intro k
  have H := high_count_bound (5^k) k le_rfl
  have HR : (5:ℝ)^k*(highCount (5^k):ℝ) ≤
      (5:ℝ)^k*(90*(2:ℝ)^k+1)+2*(17:ℝ)^k := by exact_mod_cast H
  have hPos : 0 < (5:ℝ)^k := by positivity
  rw [div_pow, div_pow, div_pow]
  have E : (25:ℝ)^k=(5:ℝ)^k*(5:ℝ)^k := by rw [←mul_pow];norm_num
  rw [E]
  field_simp
  simp only [one_pow]
  nlinarith only [HR]

/-- A stronger multiplicative bound on every prefix when the orbit
has not yet fallen below its fixed positive starting value. -/
theorem persistent_bound (n k : ℕ) (h : ∀ j < k, n ≤ T^[j] n) :
    (5*n)^k * T^[k] n ≤ coeff k n * (n+45)^k * n := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    let t := T^[k] n
    let a0 := slope t
    have ht : n ≤ t := h k (by omega)
    have ha : 1 ≤ a0 := by
      dsimp [a0]; rcases slope_cases t with h|h|h <;> omega
    have h1 := Nat.mul_le_mul_right n (T_bound t)
    have h2 : n ≤ a0*t := ht.trans (by
      have E := Nat.mul_le_mul_right t ha
      simpa using E)
    have h3 : 5*n*T t ≤ a0*(n+45)*t := by
      change 5*T t*n ≤ (a0*t+45)*n at h1
      nlinarith only [h1,h2]
    have hI := ih (fun j hj => h j (by omega))
    rw [Function.iterate_succ_apply', coeff_last, pow_succ, pow_succ]
    change (5*n)^k*(5*n)*T t ≤ coeff k n*a0*((n+45)^k*(n+45))*n
    calc
      _ = (5*n)^k*(5*n*T t) := by ring
      _ ≤ (5*n)^k*(a0*(n+45)*t) := Nat.mul_le_mul_left _ h3
      _ = (a0*(n+45))*((5*n)^k*t) := by ring
      _ ≤ (a0*(n+45))*(coeff k n*(n+45)^k*n) := Nat.mul_le_mul_left _ hI
      _ = _ := by ring

/-- Unlike the finite high-slope screen, this necessary bound survives
at arbitrarily large depth for each individual positive start. -/
private def PersistentSlope (n : ℕ) : Prop :=
  ∀ k : ℕ, (5*n)^k ≤ coeff k n*(n+45)^k

theorem no_descent_persistent (n : ℕ) (hn : 0 < n)
    (h : ∀ k : ℕ, n ≤ T^[k] n) : PersistentSlope n := by
  intro k
  have E := persistent_bound n k (fun j _ => h j)
  have H := (Nat.mul_le_mul_left ((5*n)^k) (h k)).trans E
  by_contra! hbad
  exact (Nat.mul_lt_mul_of_pos_right hbad hn).not_ge H

private theorem highCount_mono {N M : ℕ} (h : N ≤ M) : highCount N ≤ highCount M := by
  classical
  unfold highCount
  apply Finset.card_le_card
  intro n hn
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp h1).trans_le h),h2⟩

/-- Natural density zero on every interval [0,N), not only the
subsequence N=5^k. -/
theorem highSlope_density_zero :
    Filter.Tendsto (fun N : ℕ => (highCount N : ℝ)/(N : ℝ))
      Filter.atTop (nhds 0) := by
  let K : ℕ → ℕ := fun N => Nat.log 5 N + 1
  have hK : Filter.Tendsto K Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro m
    filter_upwards [Filter.eventually_ge_atTop (5^m)] with N hN
    have hn : N ≠ 0 := by
      have H : 0 < 5^m := by positivity
      omega
    have H := (Nat.le_log_iff_pow_le (by decide : 1 < 5) hn).2 hN
    dsimp [K]; omega
  have hLim : Filter.Tendsto (fun N : ℕ => 5*((highCount (5^(K N)):ℝ)/(5:ℝ)^(K N)))
      Filter.atTop (nhds 0) := by simpa using (rare_highSlope.comp hK).const_mul 5
  apply squeeze_zero (fun N => by positivity) _ hLim
  intro N
  by_cases hn : N=0
  · subst N; simp; positivity
  have hN : N ≤ 5^(K N) := (Nat.lt_pow_succ_log_self (by decide : 1 < 5) N).le
  have hP : (5:ℝ)^(K N) ≤ 5*(N:ℝ) := by
    have H := Nat.mul_le_mul_left 5 (Nat.pow_log_le_self 5 hn)
    dsimp [K]; rw [pow_succ]
    exact_mod_cast (by simpa [mul_comm] using H : (5:ℕ)^Nat.log 5 N*5 ≤ 5*N)
  have hp0 : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hp1 : 0 < (5:ℝ)^(K N) := by positivity
  calc
    _ ≤ (highCount (5^(K N)):ℝ)/(N:ℝ) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast highCount_mono hN) hp0.le
    _ ≤ _ := by
      rw [←mul_div_assoc]
      apply (div_le_div_iff₀ hp0 hp1).2
      have E := mul_le_mul_of_nonneg_left hP (show 0 ≤ (highCount (5^(K N)):ℝ) by positivity)
      nlinarith only[E]

/-- The iterate itself has a uniform mean upper bound at every depth:
the affine coefficient contributes exactly 17^k and the additive
intercept contributes at most 45*10^k across the whole block. -/
theorem sum_iterates (k : ℕ) :
    (∑ n ∈ Finset.range (5^k), T^[k] n) ≤ 17^k+45*10^k := by
  have E : 10^k=5^k*2^k := by rw [←mul_pow];norm_num
  have hPoint : ∀ n < 5^k, T^[k] n ≤ coeff k n+45*2^k := by
    intro n hn
    have H := iterate_bound k n
    rw [E] at H
    have hA := Nat.mul_le_mul_left (coeff k n) hn.le
    have hh : 5^k*T^[k] n ≤ 5^k*(coeff k n+45*2^k) := by nlinarith only[H,hA]
    by_contra! h
    exact (Nat.mul_lt_mul_of_pos_left h (show 0 < 5^k by positivity)).not_ge hh
  calc
    _ ≤ ∑ n ∈ Finset.range (5^k), (coeff k n+45*2^k) :=
      Finset.sum_le_sum (fun n hn => hPoint n (Finset.mem_range.mp hn))
    _ = _ := by
      rw [Finset.sum_add_distrib,sum_coeff,Finset.sum_const,Finset.card_range,E]
      simp only [nsmul_eq_mul, Nat.cast_id]
      ring

/-- A threshold-independent counting theorem: for every B, at most
(17^k+45*10^k)/B starting values below 5^k can still have an image ≥B. -/
theorem image_tail_bound (k B : ℕ) :
    B*((Finset.range (5^k)).filter (fun n => B ≤ T^[k] n)).card ≤ 17^k+45*10^k := by
  let U := Finset.range (5^k)
  let V := U.filter (fun n => B ≤ T^[k] n)
  change B*V.card≤_
  calc
    _ = ∑ n ∈ V, B := by simp [Nat.mul_comm]
    _ ≤ ∑ n ∈ V, T^[k] n := Finset.sum_le_sum (fun n hn => (Finset.mem_filter.mp hn).2)
    _ ≤ ∑ n ∈ U, T^[k] n :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.mp hn).1)
        (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := sum_iterates k

private def largeImageCount (k : ℕ) : ℕ :=
  ((Finset.range (5^k)).filter (fun n => 4^k ≤ T^[k] n)).card

/-- A quantitative power contraction for almost all starts in whole
blocks: the proportion with kth image ≥4^k tends to zero.
This conclusion is stronger than merely falling below the start for
all starts in the upper part of each block. -/
theorem large_image_density_zero :
    Filter.Tendsto (fun k : ℕ => (largeImageCount k : ℝ)/(5:ℝ)^k)
      Filter.atTop (nhds 0) := by
  have hLim1 : Filter.Tendsto (fun k : ℕ => (17/20:ℝ)^k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hLim2 : Filter.Tendsto (fun k : ℕ => (10/20:ℝ)^k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hLim : Filter.Tendsto (fun k : ℕ => (17/20:ℝ)^k+45*(10/20:ℝ)^k)
      Filter.atTop (nhds 0) := by simpa using hLim1.add (hLim2.const_mul 45)
  apply squeeze_zero (fun k => by positivity) _ hLim
  intro k
  have h : 4^k*largeImageCount k≤17^k+45*10^k := image_tail_bound k (4^k)
  have HR : (4:ℝ)^k*(largeImageCount k:ℝ) ≤ (17:ℝ)^k+45*(10:ℝ)^k := by exact_mod_cast h
  have e : (20:ℝ)^k=(4:ℝ)^k*(5:ℝ)^k := by rw [←mul_pow];norm_num
  rw [div_pow,div_pow,e]
  field_simp
  nlinarith only [HR]
/-- The same seventeen classes as @PaulClark4AWC's R1. The certificate
below rederives that prior finite screening from the affine lemma,
instead of treating the earlier open hypotheses as known. -/
private def OpenResidue (r : ℕ) : Prop :=
  r ∈ ({51,301,551,131,256,506,86,111,136,211,336,361,386,461,486,511,586} : Finset ℕ)

private instance (r : ℕ) : Decidable (OpenResidue r) := by unfold OpenResidue; infer_instance

private def residueTest (r : ℕ) : Prop :=
    ¬ OpenResidue r →
    (∃ j : Fin 5, coeff j.val r*5^(4-j.val)<625 ∧ T^[j.val] (625+r)<625+r) ∧
    (40 < r → ∃ j : Fin 5, T^[j.val] r<r)

private instance (r : ℕ) : Decidable (residueTest r) := by unfold residueTest; infer_instance

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
private theorem residue_table : ∀ r : Fin 625, residueTest r.val := by decide

private theorem residue_descent (n : ℕ) (hn : 40 < n) (hR : ¬ OpenResidue (n%625)) :
    ∃ k : ℕ, T^[k] n < n := by
  let r := n%625
  let q := n/625
  have E : n = r+625*q := by dsimp [r,q]; omega
  obtain ⟨h1,h2⟩ := residue_table ⟨r,Nat.mod_lt n (by decide)⟩ hR
  by_cases hq : q=0
  · have hn' : 40 < r := by omega
    obtain ⟨j,hj⟩ := h2 hn'
    exact ⟨j.val, by simpa [E,hq] using hj⟩
  · obtain ⟨j,hC,hT⟩ := h1
    change coeff j.val r * 5^(4-j.val) < 625 at hC
    change T^[j.val] (625+r) < 625+r at hT
    have hc : 5^j.val*5^(4-j.val)=625 := by
      rw [←pow_add,show j.val+(4-j.val)=4 by omega];decide
    have En : n=r+5^j.val*(5^(4-j.val)*q) := by
      calc
        _=r+625*q:=E
        _=r+5^j.val*(5^(4-j.val)*q):=by rw [←mul_assoc,hc]
    have E1 : 625+r=r+5^j.val*(5^(4-j.val)*1) := by rw [mul_one,hc];omega
    have HT := (affine_cylinder j.val r (5^(4-j.val)*q)).1
    have H1 := (affine_cylinder j.val r (5^(4-j.val)*1)).1
    rw [←En] at HT
    rw [←E1,mul_one] at H1
    have hQ : 1 ≤ q := by omega
    have hMul : coeff j.val r*5^(4-j.val)*q + (625-coeff j.val r*5^(4-j.val)) ≤ 625*q := by
      have hh := Nat.mul_le_mul_right (625-coeff j.val r*5^(4-j.val)) hQ
      have ee : coeff j.val r*5^(4-j.val)+(625-coeff j.val r*5^(4-j.val))=625 := by omega
      nlinarith only[hh,congrArg (fun z : ℕ => z*q) ee]
    let c := coeff j.val r*5^(4-j.val)
    have hC' : c < 625 := hC
    have H0 : T^[j.val] r+c <625+r := H1 ▸ hT
    have H2 : T^[j.val] n = T^[j.val] r+c*q := by rw [HT]; dsimp [c]; ring
    change c*q+(625-c)≤625*q at hMul
    have H3 : T^[j.val] r < r+(625-c) := by omega
    exact ⟨j.val,by omega⟩

private theorem T_pos (n : ℕ) (hn : 0 < n) : 0 < T n := by
  by_cases h : 5 ≤ n
  · have hq : 0 < n/5 := Nat.div_pos h (by decide)
    have ha : 0 < slope n := by rcases slope_cases n with h|h|h <;> omega
    change 0 < slope n*(n/5)+b _
    exact Nat.add_pos_left (Nat.mul_pos ha hq) _
  · interval_cases n <;> decide

private theorem iterate_pos (k n : ℕ) (hn : 0 < n) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_pos _ ih

private theorem small_table : ∀ i : Fin 41, 0 < i.val → ∃ j : Fin 12, T^[j.val] i.val=2 := by decide

theorem small_hits (n : ℕ) (hn : 0 < n) (hle : n ≤ 40) : ∃ k : ℕ, T^[k] n=2 := by
  obtain ⟨j,hj⟩ := small_table ⟨n,by omega⟩ hn
  exact ⟨j.val,hj⟩

end Pentagon189

namespace OMA.R_sierpinski_pentagon_cycle_entry_conjecture_R2
open OMA.S_sierpinski_pentagon_cycle_entry_conjecture
open Pentagon189

/-- Only the residual classes of R1, restricted to the explicit
all-depth high-slope test (a zero-density set), remain. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 625 ∈ ({51,301,551} : Finset ℕ) → 40 < n →
    HighSlope n → PersistentSlope n → ∃ k : ℕ, T^[k] n < n

def H2 : Prop :=
  ∀ n : ℕ, n % 625 ∈ ({131,256,506} : Finset ℕ) → 40 < n →
    HighSlope n → PersistentSlope n → ∃ k : ℕ, T^[k] n < n

def H3 : Prop :=
  ∀ n : ℕ, n % 625 ∈ ({86,111,136,211,336,361,386,461,486,511,586} : Finset ℕ) → 40 < n →
    HighSlope n → PersistentSlope n → ∃ k : ℕ, T^[k] n < n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_sierpinski_pentagon_cycle_entry_conjecture.main := by
  intro h1 h2 h3 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hbig : 40 < n
    · have hD : ∃ k : ℕ, T^[k] n < n := by
        by_contra! h
        have hH := no_descent_high n h
        have hP := no_descent_persistent n hn h
        by_cases c1 : n%625 ∈ ({51,301,551} : Finset ℕ)
        · obtain ⟨k,hk⟩ := h1 n c1 hbig hH hP
          exact (h k).not_gt hk
        by_cases c2 : n%625 ∈ ({131,256,506} : Finset ℕ)
        · obtain ⟨k,hk⟩ := h2 n c2 hbig hH hP
          exact (h k).not_gt hk
        by_cases c3 : n%625 ∈ ({86,111,136,211,336,361,386,461,486,511,586} : Finset ℕ)
        · obtain ⟨k,hk⟩ := h3 n c3 hbig hH hP
          exact (h k).not_gt hk
        have hR : ¬ OpenResidue (n%625) := by
          unfold OpenResidue
          simp only [Finset.mem_insert,Finset.mem_singleton] at *
          omega
        obtain ⟨k,hk⟩ := residue_descent n hbig hR
        exact (h k).not_gt hk
      obtain ⟨k,hk⟩ := hD
      obtain ⟨j,hj⟩ := ih (T^[k] n) hk (iterate_pos k n hn)
      exact ⟨j+k,by rw [Function.iterate_add_apply,hj]⟩
    · exact small_hits n hn (by omega)

end OMA.R_sierpinski_pentagon_cycle_entry_conjecture_R2
