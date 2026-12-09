import CannasHarness.CodexAIGCUnnumbered29PhaseSlice

/-! Retained complex coordinates on the genuine positive-real Delzant slice.
This constructs the set-level chart; no smoothness is asserted. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped BigOperators
namespace CannasHarness.Delzant
variable {n d : ℕ}

/-- Pairing with the chosen normal coordinates. -/
def ch29VertexNormalPairing (v : Fin d → Fin n → ℤ) (face : Fin n ↪ Fin d) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := dualProjection v x (face i)
  map_add' x y := by
    ext i
    simp only [dualProjection, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    ext i
    simp only [dualProjection, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum,
      RingHom.id_apply]

theorem ch29VertexNormalPairing_bijective (v : Fin d → Fin n → ℤ) (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i) :
    Function.Bijective (ch29VertexNormalPairing v face) := by
  let F := ch29VertexNormalPairing v face
  let s := ch28RealSection (ch28EdgeEvaluation b).symm.toLinearMap
  have h : F.comp s = LinearMap.id := by
    apply (Pi.basisFun ℝ (Fin n)).ext
    intro j
    dsimp only [s, LinearMap.comp_apply, ch28RealSection]
    rw [Module.Basis.constr_basis]
    funext i
    let a := (ch28EdgeEvaluation b).symm (Pi.basisFun ℤ (Fin n) j)
    change dualProjection v (ch28CastVector a) (face i) = Pi.basisFun ℝ (Fin n) j i
    have hA : dualProjection v (ch28CastVector a) (face i) =
        (ch28EdgeEvaluation b a i : ℝ) := by
      rw [ch28EdgeEvaluation_apply]
      simp only [dualProjection, ch28CastVector, hb, Int.cast_sum, Int.cast_mul, mul_comm]
    rw [hA]
    simp only [a, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
    by_cases hi : i = j <;> simp [hi, Pi.single_eq_of_ne]
  have hs : Function.Surjective F := fun x ↦ ⟨s x, LinearMap.congr_fun h x⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩

/-- Solve the I-coordinate moment equations for the original moment point. -/
def ch29SliceMomentPoint (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i)
    (w : Fin n → ℂ) : Fin n → ℝ :=
  ((ch29VertexNormalPairing_bijective v face b hb).2
    (fun i ↦ bounds (face i) - Real.pi * ‖w i‖ ^ 2)).choose

theorem ch29SliceMomentPoint_spec (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) (w : Fin n → ℂ) (i : Fin n) :
    dualProjection v (ch29SliceMomentPoint v bounds face b hb w) (face i) =
      bounds (face i) - Real.pi * ‖w i‖ ^ 2 :=
  congrFun (((ch29VertexNormalPairing_bijective v face b hb).2
    (fun i ↦ bounds (face i) - Real.pi * ‖w i‖ ^ 2)).choose_spec) i

/-- Retained coordinates have strict positive slack in all omitted rows. -/
def ch29SliceCoordinateDomain (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) : Set (Fin n → ℂ) :=
  {w | ∀ j ∉ range face,
    dualProjection v (ch29SliceMomentPoint v bounds face b hb w) j < bounds j}

/-- Fill the omitted coordinates by the positive square roots of their slack. -/
def ch29FillSlice (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i)
    (w : Fin n → ℂ) (j : Fin d) : ℂ := by
  classical
  exact if h : j ∈ range face then w h.choose else
    (Real.sqrt ((bounds j - dualProjection v (ch29SliceMomentPoint v bounds face b hb w) j) /
      Real.pi) : ℝ)

theorem ch29FillSlice_retained (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) (w : Fin n → ℂ) (i : Fin n) :
    ch29FillSlice v bounds face b hb w (face i) = w i := by
  classical
  have h : face i ∈ range face := ⟨i,rfl⟩
  unfold ch29FillSlice
  rw [dif_pos h, face.injective h.choose_spec]

theorem ch29FillSlice_ambientMoment (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) (w : Fin n → ℂ)
    (hw : w ∈ ch29SliceCoordinateDomain v bounds face b hb) :
    ambientMoment bounds (ch29FillSlice v bounds face b hb w) =
      dualProjection v (ch29SliceMomentPoint v bounds face b hb w) := by
  classical
  funext j
  change bounds j - Real.pi * ‖ch29FillSlice v bounds face b hb w j‖ ^ 2 = _
  by_cases hj : j ∈ range face
  · obtain ⟨i,rfl⟩ := hj
    rw [ch29FillSlice_retained]
    exact (ch29SliceMomentPoint_spec v bounds face b hb w i).symm
  · have hs := div_nonneg (sub_nonneg.mpr (hw j hj).le) Real.pi_pos.le
    unfold ch29FillSlice
    rw [dif_neg hj, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hs, mul_comm Real.pi, div_mul_cancel₀ _ Real.pi_ne_zero]
    ring

/-- The explicit fill really gives a point on the level and on the positive-real slice. -/
theorem ch29FillSlice_positiveLevel (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) (w : Fin n → ℂ)
    (hw : w ∈ ch29SliceCoordinateDomain v bounds face b hb) :
    ch29FillSlice v bounds face b hb w ∈ zeroLevel v bounds ∧
      ∀ j ∉ range face, ∃ r : ℝ, 0 < r ∧ ch29FillSlice v bounds face b hb w j = (r : ℂ) := by
  classical
  refine ⟨⟨ch29SliceMomentPoint v bounds face b hb w,
    (ch29FillSlice_ambientMoment v bounds face b hb w hw).symm⟩, ?_⟩
  intro j hj
  refine ⟨_, Real.sqrt_pos.2 (div_pos (sub_pos.mpr (hw j hj)) Real.pi_pos), ?_⟩
  unfold ch29FillSlice
  rw [dif_neg hj]

/-- A positive-real level point is reconstructed exactly from its
retained coordinates. -/
theorem ch29FillSlice_reconstruct (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) (z : Fin d → ℂ) (hz : z ∈ zeroLevel v bounds)
    (hpos : ∀ j ∉ range face, ∃ r : ℝ, 0 < r ∧ z j = (r : ℂ)) :
    (z ∘ face) ∈ ch29SliceCoordinateDomain v bounds face b hb ∧
      ch29FillSlice v bounds face b hb (z ∘ face) = z := by
  classical
  obtain ⟨x,hx⟩ := hz
  have hx' : ch29SliceMomentPoint v bounds face b hb (z ∘ face) = x := by
    apply (ch29VertexNormalPairing_bijective v face b hb).1
    funext i
    change dualProjection v (ch29SliceMomentPoint v bounds face b hb (z ∘ face)) (face i) =
      dualProjection v x (face i)
    rw [ch29SliceMomentPoint_spec]
    exact (congrFun hx (face i)).symm
  have hdom : (z ∘ face) ∈ ch29SliceCoordinateDomain v bounds face b hb := by
    intro j hj
    rw [hx', congrFun hx j]
    obtain ⟨r,hr,hzr⟩ := hpos j hj
    change bounds j - Real.pi * ‖z j‖ ^ 2 < bounds j
    rw [hzr, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact sub_lt_self _ (mul_pos Real.pi_pos (sq_pos_of_pos hr))
  refine ⟨hdom, ?_⟩
  funext j
  by_cases hj : j ∈ range face
  · obtain ⟨i,rfl⟩ := hj
    exact ch29FillSlice_retained v bounds face b hb (z ∘ face) i
  · obtain ⟨r,hr,hzr⟩ := hpos j hj
    have harg : (bounds j - dualProjection v x j) / Real.pi = r ^ 2 := by
      apply (div_eq_iff Real.pi_ne_zero).2
      rw [congrFun hx j]
      change bounds j - (bounds j - Real.pi * ‖z j‖ ^ 2) = r ^ 2 * Real.pi
      rw [hzr, Complex.norm_real, Real.norm_of_nonneg hr.le]
      ring
    unfold ch29FillSlice
    rw [dif_neg hj, hx', harg, Real.sqrt_sq hr.le, hzr]

/-- The filled coordinates and restriction are inverse at set level. -/
def ch29SliceCoordinatesEquiv (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) :
    ch29SliceCoordinateDomain v bounds face b hb ≃
      {z : Fin d → ℂ | z ∈ zeroLevel v bounds ∧
        ∀ j ∉ range face, ∃ r : ℝ, 0 < r ∧ z j = (r : ℂ)} where
  toFun w := ⟨ch29FillSlice v bounds face b hb w.1,
    ch29FillSlice_positiveLevel v bounds face b hb w.1 w.2⟩
  invFun z := ⟨z.1 ∘ face, (ch29FillSlice_reconstruct v bounds face b hb z.1 z.2.1 z.2.2).1⟩
  left_inv w := Subtype.ext (funext (ch29FillSlice_retained v bounds face b hb w.1))
  right_inv z := Subtype.ext (ch29FillSlice_reconstruct v bounds face b hb z.1 z.2.1 z.2.2).2

/-- The strict-slack domain is open in the retained complex coordinates. -/
theorem ch29SliceCoordinateDomain_isOpen (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) :
    IsOpen (ch29SliceCoordinateDomain v bounds face b hb) := by
  let e := LinearEquiv.ofBijective (ch29VertexNormalPairing v face)
    (ch29VertexNormalPairing_bijective v face b hb)
  let y (w : Fin n → ℂ) (i : Fin n) := bounds (face i) - Real.pi * ‖w i‖ ^ 2
  have hmap (w : Fin n → ℂ) : ch29SliceMomentPoint v bounds face b hb w = e.symm (y w) := by
    apply e.injective
    rw [e.apply_symm_apply]
    funext i
    exact ch29SliceMomentPoint_spec v bounds face b hb w i
  have hy : Continuous y := by
    apply continuous_pi
    intro i
    exact continuous_const.sub (continuous_const.mul ((continuous_apply i).norm.pow 2))
  have hc : Continuous (ch29SliceMomentPoint v bounds face b hb) := by
    rw [show ch29SliceMomentPoint v bounds face b hb = e.symm ∘ y from funext hmap]
    exact e.symm.toLinearMap.continuous_of_finiteDimensional.comp hy
  have he : ch29SliceCoordinateDomain v bounds face b hb =
      ⋂ j : Fin d, {w : Fin n → ℂ | j ∉ range face →
        dualProjection v (ch29SliceMomentPoint v bounds face b hb w) j < bounds j} := by
    ext w
    simp [ch29SliceCoordinateDomain]
  rw [he]
  apply isOpen_iInter_of_finite
  intro j
  by_cases hj : j ∈ range face
  · simp [hj]
  · simp only [hj, not_false_eq_true, true_implies]
    apply isOpen_lt _ continuous_const
    unfold dualProjection
    exact continuous_finset_sum _ fun i _ ↦ ((continuous_apply i).comp hc).mul continuous_const

/-- At a vertex with exactly these active facets, the chart domain contains
the origin of its retained coordinates. -/
theorem ch29Zero_mem_sliceCoordinateDomain (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) (p : Fin n → ℝ)
    (hp : p ∈ halfspacePolytope v bounds)
    (hactive : ∀ j, dualProjection v p j = bounds j ↔ j ∈ range face) :
    (0 : Fin n → ℂ) ∈ ch29SliceCoordinateDomain v bounds face b hb := by
  have h : ch29SliceMomentPoint v bounds face b hb 0 = p := by
    apply (ch29VertexNormalPairing_bijective v face b hb).1
    funext i
    change dualProjection v (ch29SliceMomentPoint v bounds face b hb 0) (face i) = dualProjection v p (face i)
    rw [ch29SliceMomentPoint_spec]
    simpa using ((hactive (face i)).mpr ⟨i,rfl⟩).symm
  intro j hj
  rw [h]
  exact lt_of_le_of_ne (hp j) (fun he ↦ hj ((hactive j).mp he))

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch29FillSlice_positiveLevel

#print axioms CannasHarness.Delzant.ch29SliceCoordinatesEquiv

#print axioms CannasHarness.Delzant.ch29SliceCoordinateDomain_isOpen
#print axioms CannasHarness.Delzant.ch29Zero_mem_sliceCoordinateDomain
