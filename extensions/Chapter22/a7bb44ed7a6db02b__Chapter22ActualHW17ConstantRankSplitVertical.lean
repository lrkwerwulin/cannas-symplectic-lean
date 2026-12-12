import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The genuine local constant-rank argument after the first component
has been made a projection: the vertical derivative must vanish, and the
whole original function descends on each connected convex chart fiber. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Topology
open Set Filter
namespace CannasHarness.Smooth.Ch22HW17.ConstantRank

variable {K R Z : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ K] [FiniteDimensional ℝ R]

/-- Surjectivity of the genuine horizontal projection on the derivative
image, together with the exact rank bound, leaves no vertical image. -/
theorem actualSplitDerivative_dropsVertical
    (L : K × R →L[ℝ] R × Z) (hproj : ∀ p, (L p).1 = p.2)
    (hrank : Module.finrank ℝ (LinearMap.range L.toLinearMap) = Module.finrank ℝ R)
    (x : K) : L (x,0) = 0 := by
  let P := LinearMap.range L.toLinearMap
  let A : P →ₗ[ℝ] R := (LinearMap.fst ℝ R Z).comp P.subtype
  have hsurj : Function.Surjective A := by
    intro r
    refine ⟨⟨L (0,r),⟨(0,r),rfl⟩⟩,?_⟩
    exact hproj (0,r)
  have hA : Function.Injective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mpr hsurj
  let v : P := ⟨L (x,0),⟨(x,0),rfl⟩⟩
  have he : A v = A 0 := by
    change (L (x,0)).1 = 0
    exact hproj (x,0)
  exact congrArg Subtype.val (hA he)

theorem actualSplitConstantRank_constantOnVertical
    {F : K × R → R × Z} {U : Set K} {V : Set R}
    (hU : IsOpen U) (hV : IsOpen V) (hC : Convex ℝ U)
    (hsplit : ∀ p ∈ U ×ˢ V, (F p).1 = p.2)
    (hF : ∀ p ∈ U ×ˢ V, DifferentiableAt ℝ F p)
    (hrank : ∀ p ∈ U ×ˢ V,
      Module.finrank ℝ (LinearMap.range (fderiv ℝ F p).toLinearMap) = Module.finrank ℝ R)
    {r : R} (hr : r ∈ V) {x y : K} (hx : x ∈ U) (hy : y ∈ U) :
    F (x,r) = F (y,r) := by
  have hrect := hU.prod hV
  let ir : K →L[ℝ] K × R := (ContinuousLinearMap.id ℝ K).prod (0 : K →L[ℝ] R)
  have allzero (k : K) (hk : k ∈ U) :
      HasFDerivAt (fun b : K => F (b,r)) (0 : K →L[ℝ] R × Z) k := by
    have hkr : (k,r) ∈ U ×ˢ V := ⟨hk,hr⟩
    have hevent : (fun p => (F p).1) =ᶠ[𝓝 (k,r)] Prod.snd :=
      Filter.eventuallyEq_of_mem (hrect.mem_nhds hkr) fun p hp => hsplit p hp
    have hprojAux := ((ContinuousLinearMap.fst ℝ R Z).hasFDerivAt.comp (k,r)
      (hF (k,r) hkr).hasFDerivAt).fderiv
    change fderiv ℝ (fun p => (F p).1) (k,r) = _ at hprojAux
    rw [hevent.fderiv_eq] at hprojAux
    have hsnd : fderiv ℝ (Prod.snd : K × R → R) (k,r) = ContinuousLinearMap.snd ℝ K R :=
      (ContinuousLinearMap.snd ℝ K R).hasFDerivAt.fderiv
    rw [hsnd] at hprojAux
    have hproj (p : K × R) : (fderiv ℝ F (k,r) p).1 = p.2 :=
      congrArg (fun T : K × R →L[ℝ] R => T p) hprojAux.symm
    have hz (v : K) : fderiv ℝ F (k,r) (v,0) = 0 :=
      actualSplitDerivative_dropsVertical _ hproj (hrank (k,r) hkr) v
    have hi : HasFDerivAt (fun b : K => (b,r)) ir k :=
      (hasFDerivAt_id (𝕜 := ℝ) k).prodMk (hasFDerivAt_const r k)
    have hf := (hF (k,r) hkr).hasFDerivAt.comp k hi
    have h0 : (fderiv ℝ F (k,r)).comp ir = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      exact hz v
    rwa [h0] at hf
  exact hC.is_const_of_fderivWithin_eq_zero
    (fun k hk => (allzero k hk).differentiableAt.differentiableWithinAt)
    (fun k hk => (allzero k hk).hasFDerivWithinAt.fderivWithin (hU.uniqueDiffWithinAt hk)) hx hy

#print axioms actualSplitDerivative_dropsVertical
#print axioms actualSplitConstantRank_constantOnVertical
end CannasHarness.Smooth.Ch22HW17.ConstantRank
