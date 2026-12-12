import CannasHarness.Chapter10GrayRankOneSolver
import CannasHarness.CodexAIGCContact
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! NEW narrow native-coordinate repair. The available W24 coordinate
proofs are adapted and rechecked against the independently proved solver;
no missing Contact Darboux IFT, centered interpolation, or normal form is
assumed. This is not the lost historical source file. -/

/-!
# Actual atlas coordinates of the original contact data

At the original base point, the defining form gives a smooth coordinate
covector and a skew, kernel-nondegenerate exterior jet. The pairing is
the actual native Mathlib exterior derivative in the chart, not an
assumed coordinate invariance or a new contact form.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch10GrayNativeContactCoordinates

open Ch10GrayRankOneSolver

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Dual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Covector E
abbrev CovariantPairing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Pairing E

/-- The actual antisymmetrized Fréchet derivative, without any Darboux data. -/
def dCoordinate (a : E → Dual E) (p : E) : CovariantPairing E :=
  fderiv ℝ a p - (fderiv ℝ a p).flip

theorem dCoordinate_skew (a : E → Dual E) (p u v : E) :
    dCoordinate a p u v = -dCoordinate a p v u := by
  change (fderiv ℝ a p) u v - (fderiv ℝ a p) v u =
    -((fderiv ℝ a p) v u - (fderiv ℝ a p) u v)
  ring

abbrev Alt1 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E [⋀^Fin 1]→L[ℝ] ℝ

/-- The canonical continuous-linear unbundling of a genuine alternating
one-form, not a new choice of local covector. -/
def unbundleOne : Alt1 E ≃L[ℝ] Dual E :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv

theorem unbundleOne_apply (A : Alt1 E) (v : E) :
    unbundleOne A v = A ![v] := by
  let c := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  exact congrArg (fun w : Alt1 E ↦ w ![v]) (c.apply_symm_apply A)

private theorem fderiv_unbundleOne_eval (α : E → Alt1 E) {p : E}
    (h : DifferentiableAt ℝ α p) (u v : E) :
    (fderiv ℝ (fun x ↦ unbundleOne (α x)) p) u v =
      (fderiv ℝ (fun x ↦ α x ![v]) p) u := by
  let J : Alt1 E →L[ℝ] Dual E := unbundleOne.toContinuousLinearMap
  have hA := J.hasFDerivAt.comp p h.hasFDerivAt
  have hE := hA.clm_apply (hasFDerivAt_const v p)
  rw [ContinuousLinearMap.comp_zero,zero_add] at hE
  have he : (fun x ↦ α x ![v]) = (fun x ↦ J (α x) v) :=
    funext fun x ↦ (unbundleOne_apply (α x) v).symm
  have hfd : fderiv ℝ (fun x ↦ unbundleOne (α x)) p =
      J.comp (fderiv ℝ α p) := hA.fderiv
  have hEv : fderiv ℝ (fun x ↦ J (α x) v) p = (J.comp (fderiv ℝ α p)).flip v :=
    hE.fderiv
  rw [he,hfd,hEv]
  rfl

/-- The exterior jet used by the actual Moser construction equals the
existing native exterior derivative of a one-form in the same chart. -/
theorem dCoordinate_unbundleOne_eq_extDeriv (α : E → Alt1 E) {p : E}
    (h : DifferentiableAt ℝ α p) (u v : E) :
    dCoordinate (fun x ↦ unbundleOne (α x)) p u v = extDeriv α p ![u,v] := by
  rw [extDeriv_apply h,Fin.sum_univ_two]
  have h₀ : (0 : Fin 2).removeNth (![u,v] : Fin 2 → E) = ![v] := by
    funext i
    have he : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have h₁ : (1 : Fin 2).removeNth (![u,v] : Fin 2 → E) = ![u] := by
    funext i
    have he : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [h₀,h₁]
  change (fderiv ℝ (fun x ↦ unbundleOne (α x)) p) u v -
    (fderiv ℝ (fun x ↦ unbundleOne (α x)) p) v u =
    (-1 : ℤ)^(0 : ℕ) • fderiv ℝ (fun x ↦ α x ![v]) p u +
    (-1 : ℤ)^(1 : ℕ) • fderiv ℝ (fun x ↦ α x ![u]) p v
  rw [fderiv_unbundleOne_eval α h u v,fderiv_unbundleOne_eval α h v u]
  simp only [pow_zero,pow_one,one_zsmul,neg_zsmul,sub_eq_add_neg]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The chart inverse has the actual identity derivative at the chart
of its own basepoint in the native tangent coordinate trivialization. -/
private theorem chart_symm_base_deriv (p : M) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm (chartAt E p p) = ContinuousLinearMap.id ℝ E := by
  have h := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ,E)) (x := p)
  rw [ModelWithCorners.range_eq_univ,mfderivWithin_univ] at h
  exact h

private theorem chart_base_deriv (p : M) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p) p = ContinuousLinearMap.id ℝ E :=
  mfderiv_extChartAt_self (I := 𝓘(ℝ,E)) (x := p)

/-- The exact coordinate covector of the original defining form. -/
def chartCovector (α : Form E M 1) (p : M) (y : E) : Dual E :=
  unbundleOne (Form.inChart α p y)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem chartCovector_contDiffOn {U : Set M} (α : Form E M 1)
    (h : Form.IsSmoothOn α U) (p : M) :
    ContDiffOn ℝ ∞ (chartCovector α p) ((chartAt E p).target ∩ (chartAt E p).symm ⁻¹' U) := by
  have hs : ContDiff ℝ ∞ (fun T : Alt1 E ↦ (unbundleOne T : Dual E)) :=
    (unbundleOne (E := E)).contDiff
  exact hs.comp_contDiffOn (h p)

theorem chartCovector_eval_base (α : Form E M 1) (p : M) (v : E) :
    chartCovector α p (chartAt E p p) v = Form.eval₁ α p v := by
  have hp : p ∈ (chartAt E p).source := mem_chart_source E p
  unfold chartCovector
  rw [unbundleOne_apply]
  change ((α ((chartAt E p).symm (chartAt E p p))).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm (chartAt E p p))) ![v] =
      Form.eval₁ α p v
  rw [(chartAt E p).left_inv hp,chart_symm_base_deriv]
  rfl

/-- At the exact chart center, the model exterior pairing is the
original evaluated two-form on the very same tangent vectors. -/
theorem chartCovector_exterior_eval_base {U : Set M} (hU : IsOpen U)
    (α : Form E M 1) (h : Form.IsSmoothOn α U) (p : M) (hp : p ∈ U) (u v : E) :
    dCoordinate (chartCovector α p) (chartAt E p p) u v =
      Form.eval₂ α.exteriorDerivative p u v := by
  let e := chartAt E p
  have hpS : p ∈ e.source := mem_chart_source E p
  have hy : e p ∈ e.target := e.map_source hpS
  have hpU : e.symm (e p) ∈ U := (e.left_inv hpS).symm ▸ hp
  have hS : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.isOpen_inter_preimage_symm hU
  have hh := (h p).contDiffAt (hS.mem_nhds ⟨hy,hpU⟩)
  have hDiff : DifferentiableAt ℝ (Form.inChart α p) (e p) := hh.differentiableAt (by simp)
  change dCoordinate (fun x ↦ unbundleOne (Form.inChart α p x)) (e p) u v = _
  rw [dCoordinate_unbundleOne_eq_extDeriv _ hDiff]
  let D := extDerivWithin (Form.inChart α p) e.target (e p)
  have hD : D = extDeriv (Form.inChart α p) (e p) := by
    unfold D extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds (e.open_target.mem_nhds hy)]
  change extDeriv (Form.inChart α p) (e p) ![u,v] =
    (D.compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p)) ![u,v]
  have he := chart_base_deriv (E := E) p
  change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p = _ at he
  rw [he,hD]
  rfl

/-- The contact distribution's native defining data produce exactly
the regular coordinate pair used by contact Moser, at its base point. -/
theorem chartCovector_regularPair [FiniteDimensional ℝ E] (H : ContactStructure E M)
    {U : Set M} (hU : IsOpen U) (α : Form E M 1) (h : IsDefiningFormOn H.hyperplanes α U)
    (p : M) (hp : p ∈ U) :
    RegularPair (chartCovector α p (chartAt E p p))
      (dCoordinate (chartCovector α p) (chartAt E p p)) := by
  refine ⟨?_,dCoordinate_skew _ _,?_⟩
  · intro hz
    apply (h.2 p hp).1
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : v = ![v 0] := by
      funext i
      have he : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    rw [hv]
    change Form.eval₁ α p (v 0) = 0
    rw [← chartCovector_eval_base α p,hz]
    rfl
  · intro u hu hKer
    have hu' : u ∈ H.hyperplanes p :=
      ((h.2 p hp).2 u).2 ((chartCovector_eval_base α p u).symm.trans hu)
    apply H.contact U α hU h p hp u hu'
    intro v hv
    rw [← chartCovector_exterior_eval_base hU α h.1 p hp u v]
    exact hKer v ((chartCovector_eval_base α p v).trans (((h.2 p hp).2 v).1 hv))

end CannasHarness.Smooth.Ch10GrayNativeContactCoordinates
