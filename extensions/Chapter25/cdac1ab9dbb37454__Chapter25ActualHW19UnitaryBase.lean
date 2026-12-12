import CannasHarness.Chapter21ActualHW16UnitaryConjugationFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.Star
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The actual unitary subtype admits a genuine logarithm chart at the
identity, modeled on the real space of skew-Hermitian matrices. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Matrix Matrix.Norms.Operator Topology
open Set Filter NormedSpace
namespace CannasHarness.Smooth.Ch25HW19Unitary
open Ch21HW16

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
attribute [local instance] hw16MatrixContinuousStar

abbrev UnitaryModel (ι : Type) [Fintype ι] := ↥(skewAdjoint.submodule ℝ (Matrix ι ι ℂ))
local notation "K" => UnitaryModel ι

omit [DecidableEq ι] in
theorem matrixFiniteReal : FiniteDimensional ℝ M := by
  change FiniteDimensional ℝ (ι → ι → ℂ)
  infer_instance

attribute [local instance] matrixFiniteReal

scoped instance skewFiniteReal (ι : Type) [Fintype ι] : FiniteDimensional ℝ (UnitaryModel ι) :=
  inferInstanceAs (FiniteDimensional ℝ (skewAdjoint.submodule ℝ (Matrix ι ι ℂ)))

omit [DecidableEq ι] in
variable (ι) in
def skewIncl : K →L[ℝ] M :=
  (skewAdjoint.submodule ℝ M).subtypeL

omit [DecidableEq ι] in
variable (ι) in
def skewProject : M →L[ℝ] K :=
  skewAdjointPartL ℝ M

omit [DecidableEq ι] in
theorem skewProject_of_skew (X : K) : skewProject ι (X : M) = X := by
  change ((skewAdjointPart ℝ (A := M)).comp (skewAdjoint.submodule ℝ M).subtype) X = X
  rw [skewAdjointPart_comp_subtype_skewAdjoint]
  rfl

omit [DecidableEq ι] in
theorem skew_coe_star (X : K) : star (X : M) = -(X : M) :=
  (skewAdjoint.mem_iff.mp X.property)

omit [DecidableEq ι] in
theorem skew_coe_adj (X : K) : (X : M)ᴴ = -(X : M) := by
  rw [← Matrix.star_eq_conjTranspose,skew_coe_star]

def unitaryExp (X : K) : U :=
  ⟨exp (X : M),exp_mem_unitary_of_mem_skewAdjoint X.property⟩

@[simp] theorem unitaryExp_val (X : K) : (unitaryExp X : M) = exp (X : M) := rfl

@[simp] theorem unitaryExp_zero : unitaryExp (0 : K) = (1 : U) := by
  apply Subtype.ext
  change exp (0:M) = 1
  rw [exp_zero]

theorem matrixExpSmooth : ContDiff ℝ ∞ (exp : M → M) :=
  contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt

theorem unitaryExp_val_smooth : ContDiff ℝ ∞ (fun X : K => (unitaryExp X : M)) := by
  change ContDiff ℝ ∞ ((exp : M → M) ∘ (skewIncl ι))
  exact matrixExpSmooth.comp (skewIncl ι).contDiff

theorem unitaryExp_ambientDerivAt_zero (X : K) :
    HasDerivAt (fun t : ℝ => (unitaryExp (t • X) : M)) (X : M) 0 := by
  change HasDerivAt (fun t : ℝ => exp (t • (X:M))) (X:M) 0
  simpa only [zero_smul,exp_zero,one_mul] using
    hasDerivAt_exp_smul_const (𝕂 := ℝ) (X:M) 0

/-- In the actual ambient exponential chart, inverse and star coincide
on U(n), so the unique small logarithm is skew-Hermitian. -/
private theorem log_skew_of_ambient_exp (e : OpenPartialHomeomorph M M)
    (he : (e : M → M) = exp) (A : U) {Z : M} (hZ : e Z = (A:M))
    (hs : star Z ∈ e.source) (hn : -Z ∈ e.source) :
    star Z = -Z := by
  apply e.injOn hs hn
  rw [he,← star_exp]
  have hA : exp Z = (A:M) := he ▸ hZ
  have hL := (Unitary.mem_iff.mp A.property).1
  have hh : exp Z * exp (-Z) = (1 : M) := by
    rw [← exp_add_of_commute (Commute.refl Z).neg_right,add_neg_cancel,exp_zero]
  rw [← hA] at hL
  calc
    star (exp Z) = star (exp Z) * (exp Z * exp (-Z)) := by rw [hh,mul_one]
    _ = exp (-Z) := by rw [← mul_assoc,hL,one_mul]

variable (ι) in
structure AmbientUnitaryLog where
  expChart : OpenPartialHomeomorph M M
  exp_exact : (expChart : M → M) = exp
  source_zero : (0 : M) ∈ expChart.source
  log_smooth : ContDiffOn ℝ ∞ expChart.symm expChart.target
  log_skew : ∀ A : U, (A : M) ∈ expChart.target →
    star (expChart.symm (A : M)) = -(expChart.symm (A : M))

theorem ambientUnitaryLog_exists : Nonempty (AmbientUnitaryLog ι) := by
  have hExp : ContDiffAt ℝ ω (exp : M → M) 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (0 : M)).contDiffAt
  have hd : HasFDerivAt (exp : M → M)
      ((ContinuousLinearEquiv.refl ℝ M : M ≃L[ℝ] M) : M →L[ℝ] M) 0 :=
    (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := M)).hasFDerivAt
  let e := hExp.toOpenPartialHomeomorph (exp : M → M) hd (by simp)
  have hE : (e : M → M) = exp := rfl
  have h0 : (0 : M) ∈ e.source := hExp.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hb : e (0 : M) = 1 := by simp only [hE,exp_zero]
  have h1 : (1 : M) ∈ e.target := hb ▸ e.map_source h0
  have hz : e.symm (1 : M) = 0 := by
    rw [← hb]
    exact e.left_inv h0
  have hLog : ContDiffAt ℝ ω e.symm (1 : M) := by
    apply e.contDiffAt_symm (f₀' := ContinuousLinearEquiv.refl ℝ M) h1
    · simpa only [hE,hz] using hd
    · simpa only [hE,hz] using hExp
  obtain ⟨W,hW,hs⟩ := hLog.contDiffOn (m := ∞) le_top (fun _ => rfl)
  obtain ⟨V,hVW,hVo,hV1⟩ := mem_nhds_iff.mp hW
  let S : Set M := (star ⁻¹' e.source) ∩ ((fun X : M => -X) ⁻¹' e.source) ∩ (exp ⁻¹' V)
  have hSo : IsOpen S := ((e.open_source.preimage continuous_star).inter
    (e.open_source.preimage continuous_neg)).inter (hVo.preimage matrixExpSmooth.continuous)
  have hS0 : (0 : M) ∈ S := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · simpa only [Set.mem_preimage,star_zero] using h0
    · simpa only [Set.mem_preimage,neg_zero] using h0
    · simpa only [Set.mem_preimage,exp_zero] using hV1
  let f := e.restrOpen S hSo
  refine ⟨⟨f,rfl,⟨h0,hS0⟩,?_,?_⟩⟩
  · change ContDiffOn ℝ ∞ e.symm f.target
    apply hs.mono
    intro x hx
    have h := f.map_target hx
    change e.symm x ∈ e.source ∩ S at h
    apply hVW
    have hV : exp (e.symm x) ∈ V := h.2.2
    have hr : exp (e.symm x) = x := f.right_inv hx
    simpa only [hr] using hV
  · intro A hA
    have h := f.map_target hA
    change e.symm (A:M) ∈ e.source ∩ S at h
    exact log_skew_of_ambient_exp e hE A (f.right_inv hA) h.2.1.1 h.2.1.2

variable (ι) in
def ambientUnitaryLog : AmbientUnitaryLog ι :=
  Classical.choice ambientUnitaryLog_exists

variable (ι) in
def unitaryBaseChart :
    OpenPartialHomeomorph U K := by
  let P := ambientUnitaryLog ι
  let e := P.expChart
  let E := unitaryExp (ι := ι)
  let Q := skewProject ι
  have hv (A : U) (hA : (A:M) ∈ e.target) :
      (Q (e.symm (A:M)) : M) = e.symm (A:M) := by
    let k : K := ⟨e.symm (A:M),P.log_skew A hA⟩
    exact congrArg Subtype.val (skewProject_of_skew k)
  exact
    { toFun := fun A => Q (e.symm (A:M))
      invFun := E
      source := (fun A : U => (A:M)) ⁻¹' e.target
      target := (fun X : K => (X:M)) ⁻¹' e.source
      map_source' := by
        intro A hA
        change (Q (e.symm (A:M)) : M) ∈ e.source
        rw [hv A hA]
        exact e.map_target hA
      map_target' := by
        intro X hX
        change exp (X:M) ∈ e.target
        rw [← P.exp_exact]
        exact e.map_source hX
      left_inv' := by
        intro A hA
        apply Subtype.ext
        change exp (Q (e.symm (A:M)) : M) = (A:M)
        rw [hv A hA,← P.exp_exact]
        exact e.right_inv hA
      right_inv' := by
        intro X hX
        change Q (e.symm (exp (X:M))) = X
        rw [← P.exp_exact,e.left_inv hX]
        exact skewProject_of_skew X
      open_source := e.open_target.preimage continuous_subtype_val
      open_target := e.open_source.preimage (skewIncl ι).continuous
      continuousOn_toFun := Q.continuous.comp_continuousOn
        (e.symm.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h))
      continuousOn_invFun := (Topology.IsInducing.subtypeVal.continuous_iff.mpr
        unitaryExp_val_smooth.continuous).continuousOn }

theorem unitaryBaseChart_one_mem : (1 : U) ∈ (unitaryBaseChart ι).source := by
  let P := ambientUnitaryLog ι
  have h := P.expChart.map_source P.source_zero
  change (1 : M) ∈ P.expChart.target
  simpa only [P.exp_exact,exp_zero] using h

@[simp] theorem unitaryBaseChart_symm_eq (X : K) :
    (unitaryBaseChart ι).symm X = unitaryExp X := rfl

@[simp] theorem unitaryBaseChart_at_one : unitaryBaseChart ι (1 : U) = 0 := by
  let P := ambientUnitaryLog ι
  have h := P.expChart.left_inv P.source_zero
  have h' : P.expChart.symm (1 : M) = 0 := by
    simpa only [P.exp_exact,exp_zero] using h
  change skewProject ι (P.expChart.symm 1) = 0
  rw [h',map_zero]

theorem unitaryLogChart_extend_smooth :
    ContDiffOn ℝ ∞ (fun X : M => skewProject ι ((ambientUnitaryLog ι).expChart.symm X))
    (ambientUnitaryLog ι).expChart.target :=
  (skewProject ι).contDiff.comp_contDiffOn (ambientUnitaryLog ι).log_smooth

#print axioms ambientUnitaryLog_exists
#print axioms unitaryBaseChart
#print axioms unitaryBaseChart_at_one
#print axioms unitaryExp_ambientDerivAt_zero
end CannasHarness.Smooth.Ch25HW19Unitary
