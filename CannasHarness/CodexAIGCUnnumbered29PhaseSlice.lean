import CannasHarness.CodexAIGCUnnumbered29FacePreimage

/-! The actual kernel-torus phase slice over a chosen vertex normal basis. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped BigOperators
namespace CannasHarness.Delzant
variable {n d : ℕ}

private def ch29PhaseProjectionHom (v : Fin d → Fin n → ℤ) :
    (Fin d → Circle) →* (Fin n → Circle) where
  toFun := torusProjection v
  map_one' := by funext j; simp [torusProjection]
  map_mul' a b := by
    funext j
    simp only [torusProjection, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

/-- A prescription on the complementary coordinates extends uniquely to
a point in the literal kernel of the actual torus projection. -/
theorem ch29Kernel_existsUnique_complement (v : Fin d → Fin n → ℤ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) (u : Fin d → Circle) :
    ∃! a : Fin d → Circle, torusProjection v a = 1 ∧
      ∀ j ∉ range face, a j = u j := by
  let f := ch29PhaseProjectionHom v
  have H := ch29TorusProjection_bijOn_support v face b hb
  obtain ⟨c,hc,he⟩ := H.2.2 (show (f u)⁻¹ ∈ (univ : Set (Fin n → Circle)) from mem_univ _)
  change f c = (f u)⁻¹ at he
  refine ⟨c * u, ⟨?_, ?_⟩, ?_⟩
  · change f (c*u) = 1
    rw [map_mul, he, inv_mul_cancel]
  · intro j hj
    change c j * u j = u j
    rw [hc j hj, one_mul]
  · rintro a ⟨ha,hau⟩
    have hS : a / u ∈ {a : Fin d → Circle | ∀ j ∉ range face, a j = 1} := by
      intro j hj
      change a j / u j = 1
      rw [hau j hj, div_self']
    have hf : f (a/u) = f c := by
      change f a = 1 at ha
      rw [map_div, ha, he, one_div]
    have hh := H.2.1 hS hc hf
    calc
      a = (a/u)*u := by simp
      _ = c*u := by rw [hh]

/-- Every point whose complementary coordinates do not vanish admits a
unique kernel element making each of them positive real, with modulus
unchanged. -/
theorem ch29Kernel_existsUnique_normalizes (v : Fin d → Fin n → ℤ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) (z : Fin d → ℂ)
    (hz : ∀ j ∉ range face, z j ≠ 0) :
    ∃! a : Fin d → Circle, torusProjection v a = 1 ∧
      ∀ j ∉ range face, diagonalAction a z j = (‖z j‖ : ℂ) := by
  classical
  have hpoint (j : Fin d) : ∃ u : Circle, j ∉ range face →
      (u : ℂ) * z j = (‖z j‖ : ℂ) := by
    by_cases h : j ∉ range face
    · have hh : ‖((‖z j‖ : ℂ) / z j)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr (hz j h))]
      refine ⟨⟨_, mem_sphere_zero_iff_norm.mpr hh⟩, fun _ ↦ ?_⟩
      exact div_mul_cancel₀ _ (hz j h)
    · exact ⟨1, fun h' ↦ (h h').elim⟩
  choose u hu using hpoint
  have hiff (a : Fin d → Circle) :
      (∀ j ∉ range face, a j = u j) ↔
        ∀ j ∉ range face, diagonalAction a z j = (‖z j‖ : ℂ) := by
    constructor
    · intro h j hj
      change (a j : ℂ) * z j = _
      rw [h j hj]
      exact hu j hj
    · intro h j hj
      apply Subtype.ext
      exact mul_right_cancel₀ (hz j hj) ((h j hj).trans (hu j hj).symm)
  simpa only [← hiff] using ch29Kernel_existsUnique_complement v face b hb u

/-- Each kernel orbit in this locus meets the positive-real phase
slice at exactly one actual zero-level point. -/
theorem ch29Kernel_existsUnique_positiveRealRepresentative
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) (z : zeroLevel v bounds)
    (hz : ∀ j ∉ range face, z.1 j ≠ 0) :
    ∃! w : zeroLevel v bounds,
      (∃ a : Fin d → Circle, torusProjection v a = 1 ∧ diagonalAction a z.1 = w.1) ∧
      ∀ j ∉ range face, ∃ r : ℝ, 0 < r ∧ w.1 j = (r : ℂ) := by
  obtain ⟨a, ⟨ha,haz⟩, hu⟩ := ch29Kernel_existsUnique_normalizes v face b hb z.1 hz
  let w : zeroLevel v bounds :=
    ⟨diagonalAction a z.1, (ch29DiagonalAction_preserves_zeroLevel v bounds a z.1).mpr z.2⟩
  refine ⟨w, ⟨⟨a,ha,rfl⟩, fun j hj ↦ ⟨‖z.1 j‖, norm_pos_iff.mpr (hz j hj), haz j hj⟩⟩, ?_⟩
  rintro y ⟨⟨c,hc,hcy⟩,hy⟩
  have he : c = a := hu c ⟨hc, fun j hj ↦ by
    obtain ⟨r,hr,hrj⟩ := hy j hj
    have hn : ‖diagonalAction c z.1 j‖ = ‖z.1 j‖ := by
      change ‖(c j : ℂ) * z.1 j‖ = ‖z.1 j‖
      rw [norm_mul, Circle.norm_coe, one_mul]
    have hcj := (congrFun hcy j).trans hrj
    rw [hcj, Complex.norm_real, Real.norm_of_nonneg hr.le] at hn
    exact hcj.trans (congrArg ((↑) : ℝ → ℂ) hn)⟩
  apply Subtype.ext
  exact hcy.symm.trans (by rw [he])

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch29Kernel_existsUnique_complement
#print axioms CannasHarness.Delzant.ch29Kernel_existsUnique_normalizes

#print axioms CannasHarness.Delzant.ch29Kernel_existsUnique_positiveRealRepresentative
