import CannasHarness.CodexAIGCMomentMaps
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

/-! Cannas §22.1 p.134: true Hamilton's equations are checked on a basis.
For a compact connected abelian group acting symplectically, the original
infinitesimal conditions already force invariance. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
noncomputable section
open Set Manifold Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch22MomentBasis

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IG" => 𝓘(ℝ,D)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IDual" => 𝓘(ℝ,D →L[ℝ] ℝ)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem point_smooth (ψ : SmoothAction D G E M) (g : G) :
    ContMDiff IM IM ∞ (ψ.action g) :=
  ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem orbit_smooth (ψ : SmoothAction D G E M) (p : M) :
    ContMDiff IG IM ∞ (fun g => ψ.action g p) :=
  ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem fundamental_transport (ψ : SmoothAction D G E M) (g : G) (p : M) (X : D) :
    mfderiv IM IM (ψ.action g) p (ψ.fundamental X p) =
      ψ.fundamental X (ψ.action g p) := by
  let f : G → M := fun h => ψ.action h p
  have he : ψ.action g ∘ f = (fun h : G => ψ.action h (ψ.action g p)) := by
    funext h
    exact (ψ.mul g h p).symm.trans ((congrArg (fun k => ψ.action k p)
      (mul_comm g h)).trans (ψ.mul h g p))
  have hd := mfderiv_comp (I := IG) (I' := IM) (I'' := IM) (1 : G)
    ((point_smooth ψ g).mdifferentiableAt (by simp))
    ((orbit_smooth ψ p).mdifferentiableAt (by simp))
  change (mfderiv IG IM (ψ.action g ∘ f) 1 : D →L[ℝ] E) =
    (mfderiv IM IM (ψ.action g) (ψ.action 1 p) : E →L[ℝ] E).comp (mfderiv IG IM f 1) at hd
  rw [he, ψ.one] at hd
  exact (DFunLike.congr_fun hd X).symm

private def actionDerivative (ψ : SmoothAction D G E M) (p : M) : D →L[ℝ] E :=
  mfderiv IG IM (fun g : G => ψ.action g p) 1

private def onRight (w : SymplecticForm E M) (p : M) (v : E) : E →ₗ[ℝ] ℝ where
  toFun u := w.form.eval₂ p u v
  map_add' u s := by
    unfold Form.eval₂
    exact DFunLike.congr_fun ((show E [⋀^Fin 2]→L[ℝ]ℝ from w.form p).curryLeft.map_add u s) ![v]
  map_smul' r u := by
    unfold Form.eval₂
    exact DFunLike.congr_fun ((show E [⋀^Fin 2]→L[ℝ]ℝ from w.form p).curryLeft.map_smul r u) ![v]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem moment_component_derivative {μ : M → D →L[ℝ] ℝ} (hμ : ContMDiff IM IDual ∞ μ)
    (p : M) (v : E) (X : D) :
    mfderiv IM IR (fun q => μ q X) p v = (show D →L[ℝ] ℝ from mfderiv IM IDual μ p v) X := by
  let ev : (D →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hs : ContMDiff IDual IR ∞ ev := ev.contMDiff
  have he := mfderiv_comp p (hs.mdifferentiableAt (by simp))
    (hμ.mdifferentiableAt (by simp))
  have he' : mfderiv IDual IR ev (μ p) = ev := by
    rw [mfderiv_eq_fderiv,ev.fderiv]
  rw [he'] at he
  exact DFunLike.congr_fun he v

variable {κ : Type*} (b : Module.Basis κ ℝ D) (ψ : SmoothAction D G E M)
  (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)

omit [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ,D) ∞ G] in
theorem moment_eq_all_of_basis (hμ : ContMDiff IM IDual ∞ μ)
    (h : ∀ i p (v : E), mfderiv IM IR (fun q => μ q (b i)) p v =
      w.form.eval₂ p (ψ.fundamental (b i) p) v) :
    ∀ X p (v : E), mfderiv IM IR (fun q => μ q X) p v =
      w.form.eval₂ p (ψ.fundamental X p) v := by
  intro X p v
  let F : D →ₗ[ℝ] ℝ := (mfderiv IM IDual μ p v).toLinearMap
  let K : D →ₗ[ℝ] ℝ := (onRight w p v).comp (actionDerivative ψ p).toLinearMap
  have he : F = K := b.ext fun i => (moment_component_derivative hμ p v (b i)).symm.trans (h i p v)
  exact (moment_component_derivative hμ p v X).trans (DFunLike.congr_fun he X)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,D) ∞ G] in
theorem abelian_adjointAtOne (g : G) (X : D) :
    adjointAtOne (D := D) g X = X := by
  rw [adjointAtOne, show (fun h : G => g * h * g⁻¹) = id from by
    funext h
    rw [mul_comm g h,mul_assoc,mul_inv_cancel,mul_one]
    rfl, mfderiv_id]
  rfl

omit [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ,D) ∞ G] in
theorem scalar_drift_differential_zero (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w) (X : D) (H : M → ℝ)
    (hH : ContMDiff IM IR ∞ H)
    (he : ∀ p (v : E), mfderiv IM IR H p v = w.form.eval₂ p (ψ.fundamental X p) v)
    (g : G) (p : M) :
    mfderiv IM IR (fun x => H (ψ.action g x) - H x) p = 0 := by
  have ha := point_smooth ψ g
  have hg : MDifferentiableAt IM IR (H ∘ ψ.action g) p :=
    (hH.mdifferentiableAt (by simp)).comp p (ha.mdifferentiableAt (by simp))
  have hh : MDifferentiableAt IM IR H p := hH.mdifferentiableAt (by simp)
  rw [show (fun x => H (ψ.action g x) - H x) = (H ∘ ψ.action g) - H from rfl,
    (hg.hasMFDerivAt.sub hh.hasMFDerivAt).mfderiv,
    mfderiv_comp p (hH.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp))]
  ext v
  change (show ℝ from mfderiv IM IR H (ψ.action g p) (mfderiv IM IM (ψ.action g) p v)) -
    (show ℝ from mfderiv IM IR H p v) = 0
  rw [sub_eq_zero,he,he,← fundamental_transport ψ g p X]
  have z := congrArg (fun F : Form E M 2 => F.eval₂ p (ψ.fundamental X p) v) (hψ g)
  unfold Form.eval₂ at z ⊢
  unfold Form.pullback at z
  have hz : (fun i : Fin 2 => mfderiv IM IM (ψ.action g) p (![ψ.fundamental X p,v] i)) =
        ![mfderiv IM IM (ψ.action g) p (ψ.fundamental X p),mfderiv IM IM (ψ.action g) p v] := by
    funext i
    fin_cases i <;> rfl
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def,hz] at z
  exact z

#print axioms fundamental_transport
#print axioms moment_component_derivative
#print axioms moment_eq_all_of_basis
#print axioms abelian_adjointAtOne
#print axioms scalar_drift_differential_zero
end CannasHarness.Smooth.Ch22MomentBasis
