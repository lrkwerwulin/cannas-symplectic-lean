import CannasHarness.Chapter03ActualGlobalDegreeOneDeRham
import CannasHarness.Chapter18ClosedOneFormLocalPotentialAtlas
import Mathlib.Topology.LocallyConstant.Basic

/-! The genuine degree-zero native form condition is the geometric condition
of local constancy of its scalar readout. This is the degree-zero bridge for
the unnumbered §3.2 generating-function discussion, not a duplicate graph theorem. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace CannasHarness.Smooth.Ch03DeRhamZero
open Ch03DeRhamOne Ch18PathPrimitive

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def nativeZeroFormValue (A : Form E M 0) : M → ℝ := fun x => A x ![]

omit [IsManifold IE ∞ M] in
@[simp] theorem native_zero_form_value_scalar_potential (f : M → ℝ) :
    nativeZeroFormValue (nativeScalarPotentialZeroForm (E:=E) f) = f := rfl

omit [IsManifold IE ∞ M] in
@[simp] theorem native_scalar_potential_zero_form_value (A : Form E M 0) :
    nativeScalarPotentialZeroForm (nativeZeroFormValue A) = A := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change A p ![] = A p v
  exact congrArg (A p) (Subsingleton.elim _ _)

omit [IsManifold IE ∞ M] in
theorem native_zero_form_value_injective : Function.Injective (nativeZeroFormValue (E:=E) (M:=M)) :=
  fun _ _ h => by simpa only [native_scalar_potential_zero_form_value] using congrArg (nativeScalarPotentialZeroForm (E:=E)) h

/-- Actual smooth local coefficients give a genuinely smooth scalar readout. -/
theorem native_zero_form_value_contMDiff (A : Form E M 0) (hA : A.IsSmooth) :
    ContMDiff IE IR ∞ (nativeZeroFormValue A) := by
  intro p
  let c := chartAt E p
  let L := ContinuousAlternatingMap.apply ℝ E ℝ (![] : Fin 0 → E)
  let R : M → ℝ := nativeZeroFormValue A
  have h : ContDiffOn ℝ ∞ (R ∘ c.symm) c.target := by
    have hc := L.contDiff.comp_contDiffOn (hA p)
    refine hc.congr (fun y _ => ?_)
    change A (c.symm y) ![] = A (c.symm y) ((mfderiv IE IE c.symm y) ∘ (![] : Fin 0 → E))
    exact congrArg (A (c.symm y)) (Subsingleton.elim _ _)
  have hs : ContMDiffOn IE IR ∞ (R ∘ c.symm) c.target := h.contMDiffOn
  have hD : ContMDiffOn IE IR ∞ ((R ∘ c.symm) ∘ c) c.source :=
    hs.comp (contMDiffOn_chart (I:=IE) (x:=p)) c.mapsTo
  have hg : ContMDiffOn IE IR ∞ R c.source := hD.congr (fun y hy => (congrArg R (c.left_inv hy)).symm)
  exact hg.contMDiffAt (c.open_source.mem_nhds (mem_chart_source E p))

omit [IsManifold IE ∞ M] in
private theorem native_locally_constant_scalar_smooth_and_zero_jet
    {f : M → ℝ} (hf : IsLocallyConstant f) :
    ContMDiff IE IR ∞ f ∧ ∀ x : M, (mfderiv IE IR f x : E →L[ℝ] ℝ) = 0 := by
  have hE (x : M) : f =ᶠ[𝓝 x] (fun _ => f x) := hf.eventually_eq x
  exact ⟨fun x => contMDiffAt_const.congr_of_eventuallyEq (hE x),
    fun x => (hE x).mfderiv_eq (I:=IE) (I':=IR) |>.trans mfderiv_const⟩

/-- Smoothness and actual pointwise closedness in the legacy univ/0 generator
are equivalent to local constancy, with no connectedness assumption. -/
theorem actual_native_closed_zero_form_iff_locally_constant (A : Form E M 0) :
    (A.IsSmoothOn (univ : Set M) ∧ ∀ p ∈ (univ : Set M), A.exteriorDerivative p = 0) ↔
      IsLocallyConstant (nativeZeroFormValue A) := by
  let v := nativeZeroFormValue A
  have hA : nativeScalarPotentialZeroForm v = A := native_scalar_potential_zero_form_value A
  constructor
  · rintro ⟨hS,hC⟩
    have hV := native_zero_form_value_contMDiff A ((native_form_isSmoothOn_univ_iff A).mp hS)
    apply (IsLocallyConstant.iff_eventually_eq v).mpr
    intro p
    apply actual_zero_native_differential_locally_constant isOpen_univ hV.contMDiffOn _ (mem_univ p)
    intro x _ dz
    have h := native_scalar_potential_zero_form_exteriorDerivative_apply v hV x (![dz] : Fin 1 → E)
    rw [hA,hC x (mem_univ x)] at h
    exact h.symm
  · intro hV
    obtain ⟨hS,hD⟩ := native_locally_constant_scalar_smooth_and_zero_jet (E:=E) (f:=v) hV
    rw [← hA]
    refine ⟨(native_form_isSmoothOn_univ_iff _).mpr (native_scalar_potential_zero_form_isSmooth v hS),
      fun p _ => ?_⟩
    apply ContinuousAlternatingMap.ext
    intro w
    exact (native_scalar_potential_zero_form_exteriorDerivative_apply v hS p w).trans
      (DFunLike.congr_fun (hD p) (w 0))

#print axioms native_zero_form_value_contMDiff
#print axioms actual_native_closed_zero_form_iff_locally_constant
end CannasHarness.Smooth.Ch03DeRhamZero
