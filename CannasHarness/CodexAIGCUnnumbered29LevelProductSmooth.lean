import CannasHarness.CodexAIGCUnnumbered29LevelProduct
import CannasHarness.CodexAIGCUnnumbered29TransitionSmooth

/-! # Ambient smooth extensions of the actual Delzant local product
Cannas da Silva, PDF 189:b006 and b008, checked local smooth formulas supporting
the regular level and principal projection. No smooth atlas is installed here. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Delzant
open Set Topology
open scoped ContDiff
variable {n d : ℕ}
variable (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (face : Fin n ↪ Fin d)
variable (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i)
local notation "J₀" => {j : Fin d // j ∉ Set.range face}
local notation "X₀" => ((Fin n → ℂ) × (J₀ → ℂ))
local notation "W₀" => ch29SliceCoordinateDomain v bounds face b hb

/-- Simultaneous ambient extension of the retained and inverse phase coordinates. -/
def ch29VertexLevelProductAmbientCoords (z : Fin d → ℂ) : X₀ :=
  (diagonalAction (ch29ExplicitGauge v face b z) z ∘ face,
    fun j ↦ (ch29ExplicitGauge v face b z j.1 : ℂ))

theorem ch29VertexLevelProductAmbientCoords_smooth :
    ContDiffOn ℝ ∞ (ch29VertexLevelProductAmbientCoords v face b) (ch29OmittedNonzero face) := by
  refine ContDiffOn.prodMk ?_ ?_
  · apply contDiffOn_pi.mpr
    intro i
    exact contDiffOn_pi.mp (ch29ExplicitNormalization_smooth v face b) (face i)
  · apply contDiffOn_pi.mpr
    intro j
    exact contDiffOn_pi.mp (ch29ExplicitGauge_smooth v face b) j.1

theorem ch29VertexLevelProductAmbientCoords_eq
    (z : ch29NonzeroPhasePatch v bounds face) :
    ch29VertexLevelProductAmbientCoords v face b z.1.1 =
      ((ch29VertexLevelProductHomeomorph v bounds face b hb z).1.1,
        fun j ↦ ((ch29VertexLevelProductHomeomorph v bounds face b hb z).2 j : ℂ)) := by
  apply Prod.ext
  · change diagonalAction (ch29ExplicitGauge v face b z.1.1) z.1.1 ∘ face =
      (ch29NormalizePhase v bounds face b hb z).1 ∘ face
    rw [ch29NormalizePhase_eq_explicit v bounds face b hb z]
  · funext j
    obtain ⟨_, hh⟩ := ch29ExplicitGauge_normalizes v face b hb z.1.1 z.2
    change (ch29ExplicitGauge v face b z.1.1 j.1 : ℂ) = (‖z.1.1 j.1‖ : ℂ) / z.1.1 j.1
    apply (eq_div_iff (z.2 j j.2)).mpr
    exact hh j j.2

/-- Feed the conjugate complementary coordinates and unit retained coordinates
to the existing monomial gauge. On the torus the conjugate inverts each phase. -/
def ch29ConjugatePhaseInput (u : J₀ → ℂ) (j : Fin d) : ℂ := by
  classical
  exact if h : j ∉ Set.range face then (starRingEnd ℂ) (u ⟨j,h⟩) else 1

private theorem conjugatePhaseInput_smooth :
    ContDiff ℝ ∞ (ch29ConjugatePhaseInput face) := by
  classical
  apply contDiff_pi.mpr
  intro j
  by_cases hj : j ∉ Set.range face
  · simpa only [ch29ConjugatePhaseInput, dif_pos hj, Function.comp_def,
      Complex.conjCLE_apply, ContinuousLinearMap.proj_apply] using
      Complex.conjCLE.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (⟨j,hj⟩ : J₀) : (J₀ → ℂ) →L[ℝ] ℂ).contDiff
  · simpa only [ch29ConjugatePhaseInput, dif_neg hj] using
      (contDiff_const (c := (1 : ℂ)) : ContDiff ℝ ∞ (fun _ : J₀ → ℂ ↦ (1 : ℂ)))

/-- Open domain for the ambient extension of the inverse product chart. -/
def ch29VertexLevelProductAmbientDomain : Set X₀ :=
  W₀ ×ˢ {u | ∀ j : J₀, u j ≠ 0}

private theorem conjugatePhaseInput_mapsTo :
    MapsTo (fun x : X₀ ↦ ch29ConjugatePhaseInput face x.2)
      (ch29VertexLevelProductAmbientDomain v bounds face b hb) (ch29OmittedNonzero face) := by
  classical
  intro x hx j hj
  simpa only [ch29ConjugatePhaseInput, dif_pos hj, map_ne_zero] using hx.2 ⟨j,hj⟩

/-- The inverse product map extended to nonzero complex phase coordinates. -/
def ch29VertexLevelProductAmbientFill (x : X₀) : Fin d → ℂ :=
  diagonalAction (ch29ExplicitGauge v face b (ch29ConjugatePhaseInput face x.2))⁻¹
    (ch29FillSlice v bounds face b hb x.1)

theorem ch29VertexLevelProductAmbientFill_smooth :
    ContDiffOn ℝ ∞ (ch29VertexLevelProductAmbientFill v bounds face b hb)
      (ch29VertexLevelProductAmbientDomain v bounds face b hb) := by
  let S := ch29VertexLevelProductAmbientDomain v bounds face b hb
  have hinput : ContDiffOn ℝ ∞ (fun x : X₀ ↦ ch29ConjugatePhaseInput face x.2) S :=
    ((conjugatePhaseInput_smooth face).comp contDiff_snd).contDiffOn
  have hfill : ContDiffOn ℝ ∞ (fun x : X₀ ↦ ch29FillSlice v bounds face b hb x.1) S :=
    (ch29FillSlice_smoothOn_and_pullback v bounds face b hb).1.comp contDiff_fst.contDiffOn
      (fun _ hx ↦ hx.1)
  apply contDiffOn_pi.mpr
  intro j
  let k (x : X₀) := (ch29ExplicitGauge v face b (ch29ConjugatePhaseInput face x.2) j : ℂ)
  have hk : ContDiffOn ℝ ∞ k S :=
    (contDiffOn_pi.mp (ch29ExplicitGauge_smooth v face b) j).comp hinput
      (conjugatePhaseInput_mapsTo v bounds face b hb)
  have hkinv := hk.inv (fun x _ ↦ Circle.coe_ne_zero
    (ch29ExplicitGauge v face b (ch29ConjugatePhaseInput face x.2) j))
  simpa only [ch29VertexLevelProductAmbientFill, diagonalAction, Pi.inv_apply, Circle.coe_inv] using
    hkinv.mul (contDiffOn_pi.mp hfill j)

#print axioms ch29VertexLevelProductAmbientCoords_smooth
#print axioms ch29VertexLevelProductAmbientCoords_eq
#print axioms ch29VertexLevelProductAmbientFill_smooth


theorem ch29VertexLevelProductAmbientDomain_isOpen :
    IsOpen (ch29VertexLevelProductAmbientDomain v bounds face b hb) := by
  refine (ch29SliceCoordinateDomain_isOpen v bounds face b hb).prod ?_
  change IsOpen ({u : J₀ → ℂ | ∀ j : J₀, u j ≠ 0})
  rw [show {u : J₀ → ℂ | ∀ j : J₀, u j ≠ 0} = ⋂ j : J₀, {u | u j ≠ 0} by ext; simp]
  exact isOpen_iInter_of_finite (fun j ↦ isOpen_ne_fun (continuous_apply j) continuous_const)

private theorem gauge_on_conjugateTorus (t : J₀ → Circle) :
    ch29ExplicitGauge v face b (ch29ConjugatePhaseInput face (fun j ↦ (t j : ℂ))) =
      ((ch29KernelComplementHomeomorph v face b hb).symm t).1 := by
  classical
  let e := ch29KernelComplementHomeomorph v face b hb
  let z := ch29ConjugatePhaseInput face (fun j ↦ (t j : ℂ))
  let u := ch29InputPhase face z
  obtain ⟨k,hk⟩ := ch29KernelMonomialLift_spec v face b hb u
  let a : {a : Fin d → Circle // torusProjection v a = 1} := ⟨ch29KernelMonomialLift v face b u, k⟩
  suffices h : a = e.symm t from congrArg Subtype.val h
  apply e.injective
  rw [e.apply_symm_apply]
  funext j
  change ch29KernelMonomialLift v face b u j.1 = t j
  rw [hk j j.2]
  have hz : z j.1 = ((t j)⁻¹ : Circle) := by
    rw [Circle.coe_inv_eq_conj]
    simp only [z, ch29ConjugatePhaseInput, dif_pos j.2]
  have hzn : z j.1 ≠ 0 := hz ▸ Circle.coe_ne_zero _
  apply Subtype.ext
  change (ch29InputPhase face z j.1 : ℂ) = (t j : ℂ)
  unfold ch29InputPhase
  rw [dif_pos ⟨j.2,hzn⟩]
  change ((‖z j.1‖ : ℂ) / z j.1) = (t j : ℂ)
  rw [hz, Circle.norm_coe, Complex.ofReal_one, Circle.coe_inv, one_div, inv_inv]

/-- On the literal product domain the ambient fill is exactly the prior
inverse homeomorphism, not a new choice of section. -/
theorem ch29VertexLevelProductAmbientFill_eq (x : W₀ × (J₀ → Circle)) :
    ch29VertexLevelProductAmbientFill v bounds face b hb (x.1.1, fun j ↦ (x.2 j : ℂ)) =
      ((ch29VertexLevelProductHomeomorph v bounds face b hb).symm x).1.1 := by
  change diagonalAction
    (ch29ExplicitGauge v face b (ch29ConjugatePhaseInput face (fun j ↦ (x.2 j : ℂ))))⁻¹
    (ch29FillSlice v bounds face b hb x.1.1) =
    diagonalAction (((ch29KernelComplementHomeomorph v face b hb).symm x.2).1)⁻¹
    (ch29FillSlice v bounds face b hb x.1.1)
  rw [gauge_on_conjugateTorus v face b hb]

#print axioms ch29VertexLevelProductAmbientDomain_isOpen
#print axioms ch29VertexLevelProductAmbientFill_eq

end CannasHarness.Delzant
