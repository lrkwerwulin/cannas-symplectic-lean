import CannasHarness.Chapter10GrayNativeAtlasRepair
import Mathlib.LinearAlgebra.Orientation

/-!
# Genuine tangent-space orientations with native chart coherence

The pinned Mathlib has linear Orientation but no manifold Orientable API.
We use its actual Orientation on every genuine tangent fibre, together
with proved local constancy under the actual chart tangent equivalences.
This is a coherent manifold orientation, not just pointwise rays or a
renamed nowhere-zero form.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch10NativeManifoldOrientation
open Ch10GrayNativeAtlasRepair
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- The genuine chart differential is an equivalence on every point
of its source, with the genuine inverse-chart differential as inverse. -/
def chartTangentEquiv (p x : M) (hx : x ∈ (chartAt E p).source) :
    TangentSpace IE x ≃ₗ[ℝ] E where
  toFun := fun v : TangentSpace IE x => chartDerivative (E := E) p x (show E from v)
  invFun := fun v : E => show TangentSpace IE x from chartInverseDerivative (E := E) p (chartAt E p x) v
  map_add' := by intro u v; exact (chartDerivative (E := E) p x).map_add u v
  map_smul' := by intro r v; exact (chartDerivative (E := E) p x).map_smul r v
  left_inv := fun v => chartDerivative_left_inv (E := E) p hx (show E from v)
  right_inv := by
    intro v
    have h := chartInverseDerivative_left_inv (E := E) p ((chartAt E p).map_source hx) v
    rw [(chartAt E p).left_inv hx] at h
    exact h

/-- Honest locally coherent manifold orientation using Mathlib's actual
Orientation on tangent fibres and actual native chart tangent maps. -/
structure NativeManifoldOrientation (d : ℕ) where
  dimension : Module.finrank ℝ E = d
  atPoint : (x : M) → Orientation ℝ (TangentSpace IE x) (Fin d)
  locally_constant : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
    ∃ hU : U ⊆ (chartAt E p).source, ∃ o : Orientation ℝ E (Fin d),
      ∀ x (hx : x ∈ U), Orientation.map (Fin d) (chartTangentEquiv p x (hU hx)) (atPoint x) = o

private theorem alt_nonzero {d : ℕ} (A : E [⋀^Fin d]→L[ℝ] ℝ) (hA : A ≠ 0) :
    A.toAlternatingMap ≠ 0 := by
  intro hz
  apply hA
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  exact hz

/-- Pullback into the native chart is the actual transported tangent
top form, including the real inverse-chart differential. -/
theorem chart_topform_readout {d : ℕ} (Ω : Form E M d) (p x : M)
    (hx : x ∈ (chartAt E p).source) :
    (Ω.inChart p (chartAt E p x)).toAlternatingMap =
      (Ω x).toAlternatingMap.compLinearMap (chartTangentEquiv p x hx).symm.toLinearMap := by
  ext v
  change Ω ((chartAt E p).symm (chartAt E p x))
    (mfderiv IE IE (chartAt E p).symm (chartAt E p x) ∘ v) = _
  rw [(chartAt E p).left_inv hx]
  rfl

/-- A nonzero native top form remains nonzero in each actual chart. -/
theorem inChart_ne_zero {d : ℕ} (Ω : Form E M d) (hΩ : ∀ x : M, Ω x ≠ 0)
    (p x : M) (hx : x ∈ (chartAt E p).source) :
    Ω.inChart p (chartAt E p x) ≠ 0 := by
  intro hz
  have he := congrArg (fun A : E [⋀^Fin d]→L[ℝ] ℝ => A.toAlternatingMap) hz
  change (Ω.inChart p (chartAt E p x)).toAlternatingMap = 0 at he
  rw [chart_topform_readout Ω p x hx] at he
  exact alt_nonzero (show E [⋀^Fin d]→L[ℝ] ℝ from Ω x) (hΩ x)
    (((Ω x).toAlternatingMap.compLinearEquiv_eq_zero_iff (chartTangentEquiv p x hx).symm).mp he)

/-- The actual orientation ray of the original top form at each fibre. -/
def orientationOf {d : ℕ} (Ω : Form E M d) (hΩ : ∀ x : M, Ω x ≠ 0) (x : M) :
    Orientation ℝ (TangentSpace IE x) (Fin d) :=
  show Orientation ℝ E (Fin d) from rayOfNeZero ℝ
    (show E [⋀^Fin d]→L[ℝ] ℝ from Ω x).toAlternatingMap
    (alt_nonzero (show E [⋀^Fin d]→L[ℝ] ℝ from Ω x) (hΩ x))

theorem orientation_chart_readout {d : ℕ} (Ω : Form E M d) (hΩ : ∀ x : M, Ω x ≠ 0)
    (p x : M) (hx : x ∈ (chartAt E p).source) :
    Orientation.map (Fin d) (chartTangentEquiv p x hx) (orientationOf Ω hΩ x) =
      rayOfNeZero ℝ (Ω.inChart p (chartAt E p x)).toAlternatingMap
        (alt_nonzero _ (inChart_ne_zero Ω hΩ p x hx)) := by
  rw [orientationOf,Orientation.map_apply]
  congr 1
  exact (chart_topform_readout Ω p x hx).symm

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Equal signs of evaluations on a fixed basis imply equality of
actual orientation rays, using the top-degree determinant identity. -/
theorem ray_eq_of_eval_product_pos {d : ℕ} (b : Basis (Fin d) ℝ E)
    (A B : E [⋀^Fin d]→ₗ[ℝ] ℝ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hpos : 0 < A b * B b) : rayOfNeZero ℝ A hA = rayOfNeZero ℝ B hB := by
  have hBn : B b ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have hScalePos : 0 < A b / B b := div_pos_iff.mpr (mul_pos_iff.mp hpos)
  have he : A = (A b / B b) • B := by
    calc
      A = A b • b.det := A.eq_smul_basis_det b
      _ = (A b / B b) • (B b • b.det) := by rw [smul_smul,div_mul_cancel₀ _ hBn]
      _ = _ := congrArg (fun C : E [⋀^Fin d]→ₗ[ℝ] ℝ => (A b / B b) • C) (B.eq_smul_basis_det b).symm
  apply (ray_eq_iff hA hB).mpr
  rw [he]
  exact SameRay.sameRay_pos_smul_left B hScalePos

/-- A smooth nowhere-zero native top form induces actual tangent
orientations with genuine local constancy in the native tangent charts. -/
theorem orientationOf_locally_constant {d : ℕ} (hd : Module.finrank ℝ E = d)
    (Ω : Form E M d) (hs : Ω.IsSmooth) (hΩ : ∀ x : M, Ω x ≠ 0) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ hU : U ⊆ (chartAt E p).source,
      ∃ o : Orientation ℝ E (Fin d), ∀ x (hx : x ∈ U),
        Orientation.map (Fin d) (chartTangentEquiv p x (hU hx)) (orientationOf Ω hΩ x) = o := by
  let e := chartAt E p
  let b := Module.finBasisOfFinrankEq ℝ E hd
  let A := Ω.inChart p (e p)
  let c : ℝ := A b
  have hp : p ∈ e.source := mem_chart_source E p
  have hy : e p ∈ e.target := e.map_source hp
  have hA : A ≠ 0 := inChart_ne_zero Ω hΩ p p hp
  have hc : c ≠ 0 := ((A.toAlternatingMap).map_basis_ne_zero_iff b).mpr (alt_nonzero A hA)
  have he : ContinuousAt e p := (e.continuousOn p hp).continuousAt (e.open_source.mem_nhds hp)
  have hC : ContinuousAt (fun x : M => (Ω.inChart p (e x)) b) p :=
    ((((hs p).contDiffAt (e.open_target.mem_nhds hy)).continuousAt).comp he).eval_const (b : Fin d → E)
  have hPos : ∀ᶠ x : M in 𝓝 p, 0 < (Ω.inChart p (e x)) b * c :=
    (hC.mul continuousAt_const).preimage_mem_nhds (isOpen_Ioi.mem_nhds (mul_self_pos.mpr hc))
  have hN : {x : M | x ∈ e.source ∧ 0 < (Ω.inChart p (e x)) b * c} ∈ 𝓝 p :=
    Filter.inter_mem (e.open_source.mem_nhds hp) hPos
  obtain ⟨U,hsub,hOpen,hpU⟩ := mem_nhds_iff.mp hN
  let hU : U ⊆ e.source := fun x hx => (hsub hx).1
  refine ⟨U,hOpen,hpU,hU,rayOfNeZero ℝ A.toAlternatingMap (alt_nonzero A hA),?_⟩
  intro x hx
  rw [orientation_chart_readout Ω hΩ p x (hU hx)]
  exact ray_eq_of_eval_product_pos b _ _ _ _ (hsub hx).2

/-- The top-form-to-orientation bridge is fully discharged. -/
def manifoldOrientationOfTopForm {d : ℕ} (hd : Module.finrank ℝ E = d)
    (Ω : Form E M d) (hs : Ω.IsSmooth) (hΩ : ∀ x : M, Ω x ≠ 0) :
    NativeManifoldOrientation (E := E) (M := M) d where
  dimension := hd
  atPoint := orientationOf Ω hΩ
  locally_constant := orientationOf_locally_constant hd Ω hs hΩ

#print axioms orientationOf_locally_constant
#print axioms manifoldOrientationOfTopForm
end CannasHarness.Smooth.Ch10NativeManifoldOrientation
