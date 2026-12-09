import CannasHarness.CodexAIGCUnnumbered29TransitionSmooth

/-! Local residual torus and moment formulas on the actual orbit chart. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped BigOperators
namespace CannasHarness.Delzant
variable {n d : ℕ}

/-- In residual coordinates t, the actual color on retained coordinate i
is the monomial with exponents from the inverse normal matrix. -/
def ch29ResidualChartCharacter (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (t : Fin n → Circle) : Fin n → Circle :=
  torusProjection (fun j ↦ b.equivFun (Pi.basisFun ℤ (Fin n) j)) t

/-- Embed those monomials in the selected coordinates and use units elsewhere. -/
def ch29ResidualChartLift (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (t : Fin n → Circle) : Fin d → Circle := by
  classical
  exact fun j ↦ if h : j ∈ range face then ch29ResidualChartCharacter b t h.choose else 1

theorem ch29ResidualChartLift_off (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (t : Fin n → Circle)
    (j : Fin d) (hj : j ∉ range face) : ch29ResidualChartLift face b t j = 1 := by
  unfold ch29ResidualChartLift
  rw [dif_neg hj]

theorem ch29ResidualChartLift_on (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (t : Fin n → Circle) (i : Fin n) :
    ch29ResidualChartLift face b t (face i) = ch29ResidualChartCharacter b t i := by
  classical
  have hi : face i ∈ range face := ⟨i,rfl⟩
  unfold ch29ResidualChartLift
  rw [dif_pos hi, face.injective hi.choose_spec]

theorem ch29ResidualChartLift_projection (v : Fin d → Fin n → ℤ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) (t : Fin n → Circle) :
    torusProjection v (ch29ResidualChartLift face b t) = t := by
  rw [ch29TorusProjection_restrict_supported v face b hb _ (ch29ResidualChartLift_off face b t)]
  rw [show ch29ResidualChartLift face b t ∘ face = ch29ResidualChartCharacter b t from
    funext (ch29ResidualChartLift_on face b t)]
  exact ch29BasisTorus_monomialRightInverse b t

variable (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i)

/-- The descended moment, evaluated in the actual quotient chart, is
literally the solution of the retained coordinate moment equations. -/
theorem ch29OrbitQuotientMoment_fillClass
    (hs : Function.Surjective (ch28RealProjection v))
    (w : ch29SliceCoordinateDomain v bounds face b hb) :
    ch29OrbitQuotientMoment v bounds hs
      ((ch29VertexQuotientHomeomorph v bounds face b hb).symm w).1 =
      ch29SliceMomentPoint v bounds face b hb w.1 := by
  rw [ch29VertexQuotientHomeomorph_symm_apply]
  let z : zeroLevel v bounds :=
    ⟨ch29FillSlice v bounds face b hb w.1,
      (ch29FillSlice_positiveLevel v bounds face b hb w.1 w.2).1⟩
  change ch29MomentRepresentative v bounds z = _
  apply ch29DualProjection_injective v hs
  rw [ch29MomentRepresentative_spec]
  exact ch29FillSlice_ambientMoment v bounds face b hb w.1 w.2

/-- A supported residual lift fixes the complementary coordinates of the
chosen positive representative, so the actual residual action preserves
the patch and is diagonal on its chart coordinates. -/
theorem ch29ResidualChart_intertwines
    (ht : Function.Surjective (torusProjection v)) (t : Fin n → Circle)
    (w : ch29SliceCoordinateDomain v bounds face b hb) :
    ∃ q : ch29VertexQuotientPatch v bounds face,
      q.1 = ch29ResidualOnClasses v bounds ht t
        ((ch29VertexQuotientHomeomorph v bounds face b hb).symm w).1 ∧
      (ch29VertexQuotientHomeomorph v bounds face b hb q).1 =
        fun i ↦ (ch29ResidualChartCharacter b t i : ℂ) * w.1 i := by
  rw [ch29VertexQuotientHomeomorph_symm_apply]
  let z : zeroLevel v bounds :=
    ⟨ch29FillSlice v bounds face b hb w.1,
      (ch29FillSlice_positiveLevel v bounds face b hb w.1 w.2).1⟩
  let a := ch29ResidualChartLift face b t
  let y := ch29DiagonalOnLevel v bounds a z
  have hyoff (j : Fin d) (hj : j ∉ range face) : y.1 j = z.1 j := by
    change (ch29ResidualChartLift face b t j : ℂ) * z.1 j = z.1 j
    rw [ch29ResidualChartLift_off face b t j hj]
    simp
  have hp : ∀ j ∉ range face, ∃ r : ℝ, 0 < r ∧ y.1 j = (r : ℂ) := by
    intro j hj
    rw [hyoff j hj]
    exact (ch29FillSlice_positiveLevel v bounds face b hb w.1 w.2).2 j hj
  have hy : y ∈ ch29NonzeroPhasePatch v bounds face := by
    intro j hj
    obtain ⟨r,hr,he⟩ := hp j hj
    rw [he]
    exact Complex.ofReal_ne_zero.mpr hr.ne'
  let u : ch29NonzeroPhasePatch v bounds face := ⟨y,hy⟩
  refine ⟨⟨Quotient.mk _ y, ⟨y,hy,rfl⟩⟩, ?_, ?_⟩
  · change Quotient.mk _ y = ch29ResidualOnClasses v bounds ht t (Quotient.mk _ z)
    have h := ch29ResidualOnClasses_of_lift v bounds ht a (Quotient.mk _ z)
    rw [ch29ResidualChartLift_projection v face b hb t] at h
    exact h.symm
  · rw [ch29VertexQuotientHomeomorph_apply_class v bounds face b hb u]
    have hN : ch29NormalizePhase v bounds face b hb u = y := by
      obtain ⟨p, -, hu⟩ := ch29Kernel_existsUnique_positiveRealRepresentative v bounds face b hb y hy
      have e₁ := hu _ ⟨ch29NormalizePhase_sameOrbit v bounds face b hb u,
        ch29NormalizePhase_positive v bounds face b hb u⟩
      have e₂ := hu y ⟨(ch29KernelOrbitSetoid v bounds).iseqv.refl y, hp⟩
      exact e₁.trans e₂.symm
    change (ch29NormalizePhase v bounds face b hb u).1 ∘ face = _
    rw [hN]
    funext i
    change (ch29ResidualChartLift face b t (face i) : ℂ) *
      ch29FillSlice v bounds face b hb w.1 (face i) = _
    rw [ch29ResidualChartLift_on, ch29FillSlice_retained]

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch29ResidualChartLift_projection
#print axioms CannasHarness.Delzant.ch29OrbitQuotientMoment_fillClass
#print axioms CannasHarness.Delzant.ch29ResidualChart_intertwines
