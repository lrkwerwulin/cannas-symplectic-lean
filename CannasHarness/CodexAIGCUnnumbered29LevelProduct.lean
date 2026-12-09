import CannasHarness.CodexAIGCUnnumbered29QuotientChart
import CannasHarness.CodexAIGCUnnumbered29PhaseSmooth

/-! # Product trivialization of the genuine Delzant level vertex patch -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Delzant
open Set Topology
open scoped ContDiff
variable {n d : ℕ}
variable (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (face : Fin n ↪ Fin d)
variable (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i)
local notation "U₀" => ch29NonzeroPhasePatch v bounds face
local notation "W₀" => ch29SliceCoordinateDomain v bounds face b hb
local notation "Q₀" => ch29VertexQuotientPatch v bounds face
local notation "T₀" => ({j : Fin d // j ∉ Set.range face} → Circle)
local notation "q₀" => Quotient.mk (ch29KernelOrbitSetoid v bounds)

private def filledLevel (w : W₀) : U₀ := by
  have hp := ch29FillSlice_positiveLevel v bounds face b hb w.1 w.2
  refine ⟨⟨ch29FillSlice v bounds face b hb w.1, hp.1⟩, ?_⟩
  intro j hj
  obtain ⟨r, hr, he⟩ := hp.2 j hj
  change ch29FillSlice v bounds face b hb w.1 j ≠ 0
  rw [he]
  exact Complex.ofReal_ne_zero.mpr hr.ne'

private def gauge (t : T₀) : Fin d → Circle :=
  ((ch29KernelComplementHomeomorph v face b hb).symm t).1

private theorem gauge_mem (t : T₀) : torusProjection v (gauge v face b hb t) = 1 :=
  ((ch29KernelComplementHomeomorph v face b hb).symm t).2

private theorem gauge_complement (t : T₀) (j : {j : Fin d // j ∉ Set.range face}) :
    gauge v face b hb t j.1 = t j :=
  (congrFun ((ch29KernelComplementHomeomorph v face b hb).apply_symm_apply t) j)

/-- A positive-real filled slice point acted on by the inverse of the
kernel lift of the complementary inverse phases. -/
def ch29VertexLevelProductFill (x : W₀ × T₀) : U₀ := by
  let a := gauge v face b hb x.2
  let z := filledLevel v bounds face b hb x.1
  let y := ch29DiagonalOnLevel v bounds a⁻¹ z.1
  refine ⟨y, ?_⟩
  intro j hj
  change ((a⁻¹ j : Circle) : ℂ) * z.1.1 j ≠ 0
  exact mul_ne_zero (Circle.coe_ne_zero _) (z.2 j hj)

private theorem productFill_level (x : W₀ × T₀) :
    (ch29VertexLevelProductFill v bounds face b hb x).1 =
      ch29DiagonalOnLevel v bounds (gauge v face b hb x.2)⁻¹
        (filledLevel v bounds face b hb x.1).1 := rfl

private theorem productFill_continuous :
    Continuous (ch29VertexLevelProductFill v bounds face b hb) := by
  have hg : Continuous (gauge v face b hb) :=
    continuous_subtype_val.comp (ch29KernelComplementHomeomorph v face b hb).symm.continuous
  have hfill : Continuous (fun w : W₀ ↦ ch29FillSlice v bounds face b hb w.1) :=
    continuousOn_iff_continuous_restrict.mp
      (ch29FillSlice_smoothOn_and_pullback v bounds face b hb).1.continuousOn
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  change Continuous (fun x : W₀ × T₀ ↦
    ((gauge v face b hb x.2 j)⁻¹ : Circle) * (ch29FillSlice v bounds face b hb x.1 j : ℂ))
  exact (continuous_subtype_val.comp ((continuous_apply j).comp
    (hg.comp continuous_snd)).inv).mul ((continuous_apply j).comp (hfill.comp continuous_fst))

private theorem productFill_inversePhase (x : W₀ × T₀) :
    ch29ComplementInversePhase v bounds face (ch29VertexLevelProductFill v bounds face b hb x) =
      x.2 := by
  funext j
  apply Subtype.ext
  obtain ⟨r, hr, he⟩ := (ch29FillSlice_positiveLevel v bounds face b hb x.1.1 x.1.2).2 j j.2
  let z := ch29VertexLevelProductFill v bounds face b hb x
  have hz : z.1.1 j = ((x.2 j)⁻¹ : Circle) * (r : ℂ) := by
    change ((gauge v face b hb x.2 j.1)⁻¹ : Circle) * (ch29FillSlice v bounds face b hb x.1.1 j : ℂ) = _
    rw [gauge_complement v face b hb x.2 j, he]
  change ((‖z.1.1 j‖ : ℂ) / z.1.1 j) = (x.2 j : ℂ)
  rw [hz, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Circle.coe_inv]
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne', Circle.coe_ne_zero]

private theorem normalized_productFill (x : W₀ × T₀) :
    ch29NormalizePhase v bounds face b hb (ch29VertexLevelProductFill v bounds face b hb x) =
      (filledLevel v bounds face b hb x.1).1 := by
  unfold ch29NormalizePhase
  rw [productFill_inversePhase]
  apply Subtype.ext
  funext j
  change (gauge v face b hb x.2 j : ℂ) *
    (((gauge v face b hb x.2 j)⁻¹ : Circle) *
      (ch29FillSlice v bounds face b hb x.1.1 j : ℂ)) = _
  rw [Circle.coe_inv, ← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]
  rfl

private theorem retain_productFill (x : W₀ × T₀) :
    ch29VertexChartRetain v bounds face b hb (ch29VertexLevelProductFill v bounds face b hb x) =
      x.1 := by
  apply Subtype.ext
  funext i
  change (ch29NormalizePhase v bounds face b hb (ch29VertexLevelProductFill v bounds face b hb x)).1
    (face i) = _
  rw [normalized_productFill]
  exact ch29FillSlice_retained v bounds face b hb x.1.1 i

private theorem productFill_retain_phase (z : U₀) :
    ch29VertexLevelProductFill v bounds face b hb
      (ch29VertexChartRetain v bounds face b hb z, ch29ComplementInversePhase v bounds face z) = z := by
  have hn : (filledLevel v bounds face b hb (ch29VertexChartRetain v bounds face b hb z)).1 =
      ch29NormalizePhase v bounds face b hb z := by
    apply Subtype.ext
    exact (ch29FillSlice_reconstruct v bounds face b hb _ (ch29NormalizePhase v bounds face b hb z).2
      (ch29NormalizePhase_positive v bounds face b hb z)).2
  apply Subtype.ext
  rw [productFill_level, hn]
  apply Subtype.ext
  funext j
  let a := gauge v face b hb (ch29ComplementInversePhase v bounds face z)
  change ((a j)⁻¹ : Circle) * ((a j : ℂ) * z.1.1 j) = z.1.1 j
  rw [Circle.coe_inv, ← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]

/-- Product coordinates on the actual saturated Delzant level patch, using
inverse phase on the complementary torus and the existing quotient coordinates. -/
def ch29VertexLevelProductHomeomorph : U₀ ≃ₜ W₀ × T₀ where
  toFun z := (ch29VertexChartRetain v bounds face b hb z, ch29ComplementInversePhase v bounds face z)
  invFun := ch29VertexLevelProductFill v bounds face b hb
  left_inv := productFill_retain_phase v bounds face b hb
  right_inv x := Prod.ext (retain_productFill v bounds face b hb x)
    (productFill_inversePhase v bounds face b hb x)
  continuous_toFun := (ch29VertexChartRetain_continuous v bounds face b hb).prodMk
    (ch29ComplementInversePhase_continuous v bounds face)
  continuous_invFun := productFill_continuous v bounds face b hb

/-- The actual orbit projection is `Prod.fst` in these product coordinates
and the already constructed quotient chart. -/
theorem ch29VertexLevelProduct_quotient_fst (z : U₀) :
    ch29VertexQuotientHomeomorph v bounds face b hb
      (⟨q₀ z.1, ⟨z.1,z.2,rfl⟩⟩ : Q₀) =
    (ch29VertexLevelProductHomeomorph v bounds face b hb z).1 :=
  ch29VertexQuotientHomeomorph_apply_class v bounds face b hb z

#print axioms ch29VertexLevelProductFill
#print axioms ch29VertexLevelProductHomeomorph
#print axioms ch29VertexLevelProduct_quotient_fst

end CannasHarness.Delzant
