import CannasHarness.CodexAIGCChapter24WeightedCircleCyclicAction

/-! Cannas §24.5, physical PDF 158:b006–159:b001. Actual circle action with
coprime weights k,l ≥ 2. The moment normalization extends the one displayed
in the preceding weighted example. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Smooth.Ch24Football
open CannasHarness.Smooth.Ch24WeightedCircle (circleRoots cyclicRootEquiv)

@[reducible] def footballAction (k l : ℕ) : MulAction Circle (ℂ × ℂ) where
  smul g z := ((g : ℂ)^k * z.1, (g : ℂ)^l * z.2)
  one_smul z := by
    change ((↑(1 : Circle) : ℂ)^k * z.1, (↑(1 : Circle) : ℂ)^l * z.2) = z
    simp
  mul_smul g h z := by
    change ((↑(g*h) : ℂ)^k * z.1, (↑(g*h) : ℂ)^l * z.2) =
      ((g : ℂ)^k * ((h : ℂ)^k * z.1), (g : ℂ)^l * ((h : ℂ)^l * z.2))
    simp only [Circle.coe_mul, mul_pow, mul_assoc]

def footballMoment (k l : ℕ) (z : ℂ × ℂ) : ℝ :=
  -((k : ℝ) * Complex.normSq z.1 + (l : ℝ) * Complex.normSq z.2) / 2

theorem footballMoment_action (k l : ℕ) (g : Circle) (z : ℂ × ℂ) :
    footballMoment k l ((footballAction k l).smul g z) = footballMoment k l z := by
  change footballMoment k l (((g : ℂ)^k * z.1), ((g : ℂ)^l * z.2)) = _
  simp [footballMoment, map_mul, map_pow, Circle.normSq_coe]

abbrev FootballLevel (k l : ℕ) (ξ : ℝ) :=
  {z : ℂ × ℂ // footballMoment k l z = ξ}

@[reducible] def footballLevelAction (k l : ℕ) (ξ : ℝ) :
    MulAction Circle (FootballLevel k l ξ) where
  smul g z := ⟨(footballAction k l).smul g z.val,
    (footballMoment_action k l g z.val).trans z.property⟩
  one_smul z := Subtype.ext ((footballAction k l).one_smul z.val)
  mul_smul g h z := Subtype.ext ((footballAction k l).mul_smul g h z.val)

private theorem smul_coordinate_fixed (n : ℕ) (g : Circle) (z : ℂ) :
    (g : ℂ)^n * z = z ↔ z = 0 ∨ g ^ n = 1 := by
  constructor
  · intro h
    by_cases hz : z = 0
    · exact Or.inl hz
    · right
      apply Circle.coe_eq_one.mp
      rw [Circle.coe_pow]
      exact mul_right_cancel₀ hz (h.trans (one_mul _).symm)
  · rintro (rfl | hg)
    · exact mul_zero _
    · rw [← Circle.coe_pow, hg, Circle.coe_one, one_mul]

theorem football_stabilizer_iff (k l : ℕ) (ξ : ℝ) (z : FootballLevel k l ξ) (g : Circle) :
    letI := footballLevelAction k l ξ
    g ∈ MulAction.stabilizer Circle z ↔
      (z.val.1 = 0 ∨ g ^ k = 1) ∧ (z.val.2 = 0 ∨ g ^ l = 1) := by
  letI := footballLevelAction k l ξ
  rw [MulAction.mem_stabilizer_iff]
  change (⟨((g : ℂ)^k * z.val.1, (g : ℂ)^l * z.val.2), _⟩ : FootballLevel k l ξ) = z ↔ _
  rw [Subtype.ext_iff, Prod.ext_iff]
  exact and_congr (smul_coordinate_fixed k g z.val.1) (smul_coordinate_fixed l g z.val.2)

private theorem footballLevel_not_both_zero (k l : ℕ) (ξ : ℝ) (hξ : ξ < 0)
    (z : FootballLevel k l ξ) : ¬ (z.val.1 = 0 ∧ z.val.2 = 0) := by
  rintro ⟨h₁,h₂⟩
  have hm := z.property
  unfold footballMoment at hm
  simp [h₁,h₂] at hm
  linarith

theorem football_stabilizer_first_axis (k l : ℕ) (ξ : ℝ) (hξ : ξ < 0)
    (z : FootballLevel k l ξ) (hz : z.val.2 = 0) :
    letI := footballLevelAction k l ξ
    MulAction.stabilizer Circle z = circleRoots k := by
  letI := footballLevelAction k l ξ
  have hn : z.val.1 ≠ 0 := fun h => footballLevel_not_both_zero k l ξ hξ z ⟨h,hz⟩
  ext g
  rw [football_stabilizer_iff]
  change (z.val.1 = 0 ∨ g ^ k = 1) ∧ (z.val.2 = 0 ∨ g ^ l = 1) ↔ g ^ k = 1
  simp [hz,hn]

theorem football_stabilizer_second_axis (k l : ℕ) (ξ : ℝ) (hξ : ξ < 0)
    (z : FootballLevel k l ξ) (hz : z.val.1 = 0) :
    letI := footballLevelAction k l ξ
    MulAction.stabilizer Circle z = circleRoots l := by
  letI := footballLevelAction k l ξ
  have hn : z.val.2 ≠ 0 := fun h => footballLevel_not_both_zero k l ξ hξ z ⟨hz,h⟩
  ext g
  rw [football_stabilizer_iff]
  change (z.val.1 = 0 ∨ g ^ k = 1) ∧ (z.val.2 = 0 ∨ g ^ l = 1) ↔ g ^ l = 1
  simp [hz,hn]

theorem football_stabilizer_overlap (k l : ℕ) (hkl : k.Coprime l) (ξ : ℝ)
    (z : FootballLevel k l ξ) (h₁ : z.val.1 ≠ 0) (h₂ : z.val.2 ≠ 0) :
    letI := footballLevelAction k l ξ
    MulAction.stabilizer Circle z = ⊥ := by
  letI := footballLevelAction k l ξ
  ext g
  rw [football_stabilizer_iff, Subgroup.mem_bot]
  simp only [h₁,h₂,false_or]
  constructor
  · rintro ⟨hk,hl⟩
    have hd : orderOf g ∣ k.gcd l :=
      Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hk) (orderOf_dvd_iff_pow_eq_one.mpr hl)
    rw [hkl.gcd_eq_one] at hd
    simpa using (orderOf_dvd_iff_pow_eq_one.mp hd)
  · rintro rfl
    exact ⟨one_pow _,one_pow _⟩

private theorem football_axis_height (n : ℕ) (hn : 0 < n) (ξ : ℝ) (hξ : ξ < 0) :
    (n : ℝ) * Complex.normSq (Real.sqrt (-2 * ξ / n) : ℂ) = -2 * ξ := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (div_nonneg (by linarith) hnr.le),
    mul_div_cancel₀ _ hnr.ne']

theorem football_axis_representatives (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (ξ : ℝ) (hξ : ξ < 0) :
    ∃ a b : FootballLevel k l ξ, a.val.2 = 0 ∧ b.val.1 = 0 := by
  refine ⟨⟨((Real.sqrt (-2 * ξ / k) : ℂ),0), ?_⟩,
    ⟨(0,(Real.sqrt (-2 * ξ / l) : ℂ)), ?_⟩, rfl, rfl⟩
  · unfold footballMoment
    simp only [map_zero,mul_zero,add_zero]
    rw [football_axis_height k hk ξ hξ]
    ring
  · unfold footballMoment
    simp only [map_zero,mul_zero,zero_add]
    rw [football_axis_height l hl ξ hξ]
    ring

def football_stabilizer_first_axis_cyclic (k l : ℕ) [NeZero k] (ξ : ℝ) (hξ : ξ < 0)
    (z : FootballLevel k l ξ) (hz : z.val.2 = 0) :
    letI := footballLevelAction k l ξ
    Multiplicative (ZMod k) ≃* MulAction.stabilizer Circle z :=
  (cyclicRootEquiv k).trans (MulEquiv.subgroupCongr (football_stabilizer_first_axis k l ξ hξ z hz).symm)

def football_stabilizer_second_axis_cyclic (k l : ℕ) [NeZero l] (ξ : ℝ) (hξ : ξ < 0)
    (z : FootballLevel k l ξ) (hz : z.val.1 = 0) :
    letI := footballLevelAction k l ξ
    Multiplicative (ZMod l) ≃* MulAction.stabilizer Circle z :=
  (cyclicRootEquiv l).trans (MulEquiv.subgroupCongr (football_stabilizer_second_axis k l ξ hξ z hz).symm)

def footballInvariant (k l : ℕ) (z : ℂ × ℂ) : ℝ × ℂ :=
  (Complex.normSq z.2, z.1 ^ l * (starRingEnd ℂ z.2)^k)

theorem footballInvariant_action (k l : ℕ) (g : Circle) (z : ℂ × ℂ) :
    footballInvariant k l ((footballAction k l).smul g z) = footballInvariant k l z := by
  apply Prod.ext
  · change Complex.normSq ((g : ℂ)^l * z.2) = Complex.normSq z.2
    rw [map_mul, map_pow, Circle.normSq_coe, one_pow, one_mul]
  · change ((g : ℂ)^k * z.1)^l * (starRingEnd ℂ ((g : ℂ)^l * z.2))^k =
      z.1^l * (starRingEnd ℂ z.2)^k
    rw [map_mul, map_pow, mul_pow, mul_pow, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
      ← pow_mul, ← pow_mul, Nat.mul_comm l k]
    calc
      _ = ((g : ℂ)^(k*l) * ((g : ℂ)⁻¹)^(k*l)) * (z.1^l * (starRingEnd ℂ z.2)^k) := by ring
      _ = _ := by rw [← mul_pow, mul_inv_cancel₀ (Circle.coe_ne_zero g), one_pow, one_mul]

private def footballPhase (u v : ℂ) (hu : u ≠ 0)
    (hn : Complex.normSq v = Complex.normSq u) : Circle :=
  ⟨v / u, by
    change v / u ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_div]
    have hnorm : ‖v‖ = ‖u‖ := by
      apply (sq_eq_sq₀ (norm_nonneg v) (norm_nonneg u)).mp
      simpa only [Complex.normSq_eq_norm_sq] using hn
    rw [hnorm, div_self (norm_ne_zero_iff.mpr hu)]⟩

private theorem footballPhase_mul (u v : ℂ) (hu : u ≠ 0)
    (hn : Complex.normSq v = Complex.normSq u) :
    (footballPhase u v hu hn : ℂ) * u = v :=
  div_mul_cancel₀ _ hu

private theorem footballCircle_pow_surj (n : ℕ) (hn : 0 < n) :
    Function.Surjective (fun a : Circle => a ^ n) := by
  intro a
  obtain ⟨t,ht⟩ := Circle.exp_surjective a
  refine ⟨Circle.exp (t / n),?_⟩
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (Circle.exp (t / n))^n = a
  rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ hnR, ht]

private theorem footballPhase_compatible (k l : ℕ) (hkl : k.Coprime l) (a b : Circle)
    (h : a ^ l = b ^ k) : ∃ g : Circle, g ^ k = a ∧ g ^ l = b := by
  let u := Nat.gcdA k l
  let v := Nat.gcdB k l
  have hb : (k : ℤ) * u + (l : ℤ) * v = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hkl.gcd_eq_one]
    rfl
  refine ⟨a ^ u * b ^ v, ?_, ?_⟩
  · rw [mul_pow]
    calc
      (a ^ u)^k * (b ^ v)^k = (a ^ k)^u * (b ^ k)^v := by
        simp only [← zpow_natCast, ← zpow_mul, mul_comm u, mul_comm v]
      _ = a := by rw [← h, ← zpow_natCast a k, ← zpow_natCast a l, ← zpow_mul, ← zpow_mul,
        ← zpow_add, hb, zpow_one]
  · rw [mul_pow]
    calc
      (a ^ u)^l * (b ^ v)^l = (a ^ l)^u * (b ^ l)^v := by
        simp only [← zpow_natCast, ← zpow_mul, mul_comm u, mul_comm v]
      _ = b := by rw [h, ← zpow_natCast b k, ← zpow_natCast b l, ← zpow_mul, ← zpow_mul,
        ← zpow_add, hb, zpow_one]

/-- On the literal negative level, the real height and weighted complex
phase polynomial separate all actual orbits, including both axes. -/
theorem football_orbitRel_iff_invariant (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hkl : k.Coprime l) (ξ : ℝ) (hξ : ξ < 0) (z w : FootballLevel k l ξ) :
    letI := footballLevelAction k l ξ
    MulAction.orbitRel Circle (FootballLevel k l ξ) w z ↔
      footballInvariant k l w.val = footballInvariant k l z.val := by
  letI := footballLevelAction k l ξ
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g,rfl⟩
    exact footballInvariant_action k l g z.val
  · intro h
    have h₂ : Complex.normSq w.val.2 = Complex.normSq z.val.2 := congrArg Prod.fst h
    have h₁ : Complex.normSq w.val.1 = Complex.normSq z.val.1 := by
      have hp := w.property.trans z.property.symm
      unfold footballMoment at hp
      rw [h₂] at hp
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      apply mul_left_cancel₀ hkR
      linarith
    by_cases hz₁ : z.val.1 = 0
    · have hw₁ := Complex.normSq_eq_zero.mp (by simpa only [hz₁,map_zero] using h₁)
      have hz₂ := fun he => footballLevel_not_both_zero k l ξ hξ z ⟨hz₁,he⟩
      obtain ⟨g,hg⟩ := footballCircle_pow_surj l hl (footballPhase z.val.2 w.val.2 hz₂ h₂)
      change g ^ l = footballPhase z.val.2 w.val.2 hz₂ h₂ at hg
      refine ⟨g,Subtype.ext (Prod.ext ?_ ?_)⟩
      · change (g : ℂ)^k * z.val.1 = w.val.1
        rw [hz₁,hw₁,mul_zero]
      · change (g : ℂ)^l * z.val.2 = w.val.2
        rw [← Circle.coe_pow,hg]
        exact footballPhase_mul _ _ _ _
    by_cases hz₂ : z.val.2 = 0
    · have hw₂ := Complex.normSq_eq_zero.mp (by simpa only [hz₂,map_zero] using h₂)
      obtain ⟨g,hg⟩ := footballCircle_pow_surj k hk (footballPhase z.val.1 w.val.1 hz₁ h₁)
      change g ^ k = footballPhase z.val.1 w.val.1 hz₁ h₁ at hg
      refine ⟨g,Subtype.ext (Prod.ext ?_ ?_)⟩
      · change (g : ℂ)^k * z.val.1 = w.val.1
        rw [← Circle.coe_pow,hg]
        exact footballPhase_mul _ _ _ _
      · change (g : ℂ)^l * z.val.2 = w.val.2
        rw [hz₂,hw₂,mul_zero]
    let a := footballPhase z.val.1 w.val.1 hz₁ h₁
    let b := footballPhase z.val.2 w.val.2 hz₂ h₂
    have ha : (a : ℂ) * z.val.1 = w.val.1 := footballPhase_mul _ _ _ _
    have hb : (b : ℂ) * z.val.2 = w.val.2 := footballPhase_mul _ _ _ _
    have hc : a ^ l = b ^ k := by
      apply Circle.coe_injective
      rw [Circle.coe_pow,Circle.coe_pow]
      have e := congrArg Prod.snd h
      change w.val.1 ^ l * (starRingEnd ℂ w.val.2)^k =
        z.val.1 ^ l * (starRingEnd ℂ z.val.2)^k at e
      rw [← ha, ← hb, mul_pow, map_mul, mul_pow, ← Circle.coe_inv_eq_conj, Circle.coe_inv] at e
      have hnon : z.val.1 ^ l * (starRingEnd ℂ z.val.2)^k ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hz₁) (pow_ne_zero _ ((map_ne_zero _).2 hz₂))
      have e' : (((a : ℂ)^l) * (((b : ℂ)⁻¹)^k)) = 1 := by
        apply mul_right_cancel₀ hnon
        linear_combination e
      rw [← mul_one ((b : ℂ)^k), ← e'] 
      rw [inv_pow]
      field_simp [Circle.coe_ne_zero b]
    obtain ⟨g,hg₁,hg₂⟩ := footballPhase_compatible k l hkl a b hc
    refine ⟨g,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change (g : ℂ)^k * z.val.1 = w.val.1
      rw [← Circle.coe_pow,hg₁,ha]
    · change (g : ℂ)^l * z.val.2 = w.val.2
      rw [← Circle.coe_pow,hg₂,hb]

theorem footballLevel_isCompact (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (ξ : ℝ) :
    IsCompact {z : ℂ × ℂ | footballMoment k l z = ξ} := by
  let A := Metric.closedBall (0 : ℂ) (Real.sqrt (-2 * ξ / k))
  let B := Metric.closedBall (0 : ℂ) (Real.sqrt (-2 * ξ / l))
  have hC : IsCompact (A ×ˢ B) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hm : Continuous (footballMoment k l) := by
    unfold footballMoment
    exact ((continuous_const.mul (Complex.continuous_normSq.comp continuous_fst)).add
      (continuous_const.mul (Complex.continuous_normSq.comp continuous_snd))).neg.div_const _
  refine hC.of_isClosed_subset (isClosed_eq hm continuous_const) ?_
  intro z hz
  change footballMoment k l z = ξ at hz
  change (z.1 ∈ A) ∧ (z.2 ∈ B)
  unfold footballMoment at hz
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  constructor
  · change z.1 ∈ Metric.closedBall (0 : ℂ) _
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [← Complex.normSq_eq_norm_sq, le_div_iff₀ hkR]
    have hnon := mul_nonneg hlR.le (Complex.normSq_nonneg z.2)
    nlinarith
  · change z.2 ∈ Metric.closedBall (0 : ℂ) _
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [← Complex.normSq_eq_norm_sq, le_div_iff₀ hlR]
    have hnon := mul_nonneg hkR.le (Complex.normSq_nonneg z.1)
    nlinarith

abbrev FootballInvariantRange (k l : ℕ) (ξ : ℝ) :=
  Set.range (fun z : FootballLevel k l ξ => footballInvariant k l z.val)

/-- The actual quotient topology of the football is the subspace topology
on the range of the explicit weighted phase invariant. -/
def footballOrbitHomeomorphInvariantRange (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hkl : k.Coprime l) (ξ : ℝ) (hξ : ξ < 0) :
    letI := footballLevelAction k l ξ
    MulAction.orbitRel.Quotient Circle (FootballLevel k l ξ) ≃ₜ FootballInvariantRange k l ξ := by
  letI := footballLevelAction k l ξ
  letI : CompactSpace (FootballLevel k l ξ) :=
    isCompact_iff_compactSpace.mp (footballLevel_isCompact k l hk hl ξ)
  let f (z : FootballLevel k l ξ) : FootballInvariantRange k l ξ :=
    ⟨footballInvariant k l z.val, ⟨z,rfl⟩⟩
  have h1 : Continuous (fun z : FootballLevel k l ξ => z.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have h2 : Continuous (fun z : FootballLevel k l ξ => z.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hf : Continuous f :=
    ((Complex.continuous_normSq.comp h2).prodMk
      ((h1.pow l).mul ((Complex.continuous_conj.comp h2).pow k))).subtype_mk _
  have hs (z w : FootballLevel k l ξ) (h : MulAction.orbitRel Circle _ z w) :
      f z = f w :=
    Subtype.ext ((football_orbitRel_iff_invariant k l hk hl hkl ξ hξ w z).mp h)
  let qf : MulAction.orbitRel.Quotient Circle (FootballLevel k l ξ) → FootballInvariantRange k l ξ :=
    Quotient.lift f hs
  have hq : Continuous qf := hf.quotient_lift hs
  have hinj : Function.Injective qf := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro z w h
    apply Quotient.sound
    exact (football_orbitRel_iff_invariant k l hk hl hkl ξ hξ w z).mpr (congrArg Subtype.val h)
  have hsurj : Function.Surjective qf := by
    rintro ⟨v,z,rfl⟩
    exact ⟨Quotient.mk _ z,rfl⟩
  exact (show Continuous (Equiv.ofBijective qf ⟨hinj,hsurj⟩) from hq).homeoOfEquivCompactToT2

#print axioms footballLevel_isCompact
#print axioms footballOrbitHomeomorphInvariantRange
#print axioms footballInvariant_action
#print axioms football_orbitRel_iff_invariant
#print axioms footballMoment_action
#print axioms football_stabilizer_iff
#print axioms football_stabilizer_first_axis
#print axioms football_stabilizer_second_axis
#print axioms football_stabilizer_overlap
#print axioms football_axis_representatives
#print axioms football_stabilizer_first_axis_cyclic
#print axioms football_stabilizer_second_axis_cyclic
end CannasHarness.Smooth.Ch24Football
