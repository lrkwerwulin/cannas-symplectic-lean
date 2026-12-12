import CannasHarness.Chapter13RawTwoFormPairing
import CannasHarness.Chapter13PolarMetricUniqueness
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Intrinsic polar factors on arbitrary actual bundle fibers
A fiber is transported by any actual continuous linear equivalence from
a fixed finite-dimensional Hilbert model. Uniqueness makes the result
independent of the chosen equivalence. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch13BundlePolarLinear
open Ch13PolarOperatorRoot Ch13PolarRootAlgebra Ch13FixedPolar
  Ch13VariableMetricPolar Ch13PolarMetricUniqueness Ch13RawTwoFormPairing
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Riesz representative of an actual continuous bilinear pairing. -/
def riesz (g : H →L[ℝ] H →L[ℝ] ℝ) : Op H :=
  letI : CompleteSpace H := FiniteDimensional.complete ℝ H
  (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearMap.comp g

theorem riesz_pair (g : H →L[ℝ] H →L[ℝ] ℝ) (u v : H) :
    inner ℝ (riesz g u) v = g u v := by
  letI : CompleteSpace H := FiniteDimensional.complete ℝ H
  exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := v) (y := g u)

/-- Model metric and symplectic operators are made from the same actual
pairings in the same actual fiber, rather than supplied separately. -/
def modelG (S : H ≃L[ℝ] V) (g : V →L[ℝ] V →L[ℝ] ℝ) : Op H :=
  riesz (g.bilinearComp S.toContinuousLinearMap S.toContinuousLinearMap)
def modelW (S : H ≃L[ℝ] V) (w : TwoForm V) : Op H :=
  riesz (twoFormFlat (w.compContinuousLinearMap S.toContinuousLinearMap))

theorem modelG_pair (S : H ≃L[ℝ] V) (g : V →L[ℝ] V →L[ℝ] ℝ) (u v : H) :
    metricPair (modelG S g) u v = g (S u) (S v) := riesz_pair _ _ _
theorem modelW_pair (S : H ≃L[ℝ] V) (w : TwoForm V) (u v : H) :
    inner ℝ (modelW S w u) v = w ![S u,S v] := by
  rw [modelW,riesz_pair,twoFormFlat_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

def FiberPolar (g : V →L[ℝ] V →L[ℝ] ℝ) (w : TwoForm V)
    (J P : V →L[ℝ] V) : Prop :=
  (∀ u v, g (J u) (J v) = g u v) ∧
  (∀ u v, g (P u) v = g u (P v)) ∧
  (∀ u, u ≠ 0 → 0 < g (P u) u) ∧
  ∀ u v, g (J (P u)) v = w ![u,v]

theorem modelG_positive (S : H ≃L[ℝ] V) (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hs : ∀ u v, g u v = g v u) (hp : ∀ u, u ≠ 0 → 0 < g u u) :
    SymmetricPositive (modelG S g) := by
  constructor
  · intro u v
    change inner ℝ (modelG S g u) v = inner ℝ u (modelG S g v)
    exact (modelG_pair S g u v).trans
      ((hs _ _).trans ((modelG_pair S g v u).symm.trans (real_inner_comm _ _)))
  · intro u hu
    change 0 < metricPair (modelG S g) u u
    rw [modelG_pair]
    exact hp _ (fun hz => hu (S.injective (hz.trans S.map_zero.symm)))

theorem modelW_skew_inj (S : H ≃L[ℝ] V) (w : TwoForm V)
    (hN : ∀ u, (∀ v, w ![u,v] = 0) → u = 0) :
    SkewOp (modelW S w) ∧ Function.Injective (modelW S w) := by
  constructor
  · intro u v
    exact (modelW_pair S w u v).trans
      ((twoForm_swap w _ _).trans (congrArg Neg.neg
        ((modelW_pair S w v u).symm.trans (real_inner_comm _ _))))
  · apply (modelW S w).ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u hu
    change modelW S w u = 0 at hu
    have hz : S u = 0 := hN _ (by
      intro v
      have h := modelW_pair S w u (S.symm v)
      rw [S.apply_symm_apply,hu,inner_zero_left] at h
      exact h.symm)
    exact S.injective (hz.trans S.map_zero.symm)

def transportedJ (S : H ≃L[ℝ] V) (g : V →L[ℝ] V →L[ℝ] ℝ) (w : TwoForm V) :
    V →L[ℝ] V := S.toContinuousLinearMap.comp
      ((metricPolarJ (modelG S g) (modelW S w)).comp S.symm.toContinuousLinearMap)
def transportedP (S : H ≃L[ℝ] V) (g : V →L[ℝ] V →L[ℝ] ℝ) (w : TwoForm V) :
    V →L[ℝ] V := S.toContinuousLinearMap.comp
      ((metricPolarP (modelG S g) (modelW S w)).comp S.symm.toContinuousLinearMap)

theorem transported_spec (S : H ≃L[ℝ] V) (g : V →L[ℝ] V →L[ℝ] ℝ) (w : TwoForm V)
    (hs : ∀ u v, g u v = g v u) (hp : ∀ u, u ≠ 0 → 0 < g u u)
    (hN : ∀ u, (∀ v, w ![u,v] = 0) → u = 0) :
    let J := transportedJ S g w
    let P := transportedP S g w
    (∀ u, J (J u) = -u) ∧ FiberPolar g w J P ∧
      ∀ u v, w ![u,J v] = g (P u) v := by
  let G := modelG S g
  let W := modelW S w
  have h := metricPolar_spec G W (modelG_positive S g hs hp)
    (modelW_skew_inj S w hN).1 (modelW_skew_inj S w hN).2
  let J := transportedJ S g w
  let P := transportedP S g w
  have hj (u : V) : S.symm (J u) = metricPolarJ G W (S.symm u) := S.symm_apply_apply _
  have hpp (u : V) : S.symm (P u) = metricPolarP G W (S.symm u) := S.symm_apply_apply _
  have hg (u v : V) : metricPair G (S.symm u) (S.symm v) = g u v := by
    rw [modelG_pair,S.apply_symm_apply,S.apply_symm_apply]
  have hw (u v : V) : inner ℝ (W (S.symm u)) (S.symm v) = w ![u,v] := by
    rw [modelW_pair,S.apply_symm_apply,S.apply_symm_apply]
  refine ⟨?_,⟨?_,?_,?_,?_⟩,?_⟩
  · intro u
    apply S.symm.injective
    rw [hj,hj,h.1,map_neg]
  · intro u v
    rw [← hg (J u) (J v),← hg u v,hj,hj]
    exact h.2.1 _ _
  · intro u v
    rw [← hg (P u) v,← hg u (P v),hpp,hpp]
    exact h.2.2.1 _ _
  · intro u hu
    rw [← hg (P u) u,hpp]
    exact h.2.2.2.1 _ (fun hz => hu (S.symm.injective (hz.trans S.symm.map_zero.symm)))
  · intro u v
    rw [← hg (J (P u)) v,← hw u v,hj,hpp]
    exact h.2.2.2.2.1 _ _
  · intro u v
    rw [← hw u (J v),← hg (P u) v,hj,hpp]
    exact h.2.2.2.2.2 _ _

/-- The native polar characterization identifies its coefficient in any
other actual frame; no equivariance hypothesis is added. -/
theorem fiberPolar_coordinate_unique (S : H ≃L[ℝ] V)
    (g : V →L[ℝ] V →L[ℝ] ℝ) (w : TwoForm V)
    (hs : ∀ u v, g u v = g v u) (hp : ∀ u, u ≠ 0 → 0 < g u u)
    (hN : ∀ u, (∀ v, w ![u,v] = 0) → u = 0)
    (J P : V →L[ℝ] V) (h : FiberPolar g w J P) :
    S.symm.toContinuousLinearMap.comp (J.comp S.toContinuousLinearMap) =
      metricPolarJ (modelG S g) (modelW S w) := by
  let j := S.symm.toContinuousLinearMap.comp (J.comp S.toContinuousLinearMap)
  let p := S.symm.toContinuousLinearMap.comp (P.comp S.toContinuousLinearMap)
  have hj (u : H) : S (j u) = J (S u) := S.apply_symm_apply _
  have hpp (u : H) : S (p u) = P (S u) := S.apply_symm_apply _
  apply (metricPolar_unique (modelG S g) (modelW S w) j p
    (modelG_positive S g hs hp) (modelW_skew_inj S w hN).1 (modelW_skew_inj S w hN).2
    ?_ ?_ ?_ ?_).1
  · intro u v
    rw [modelG_pair,modelG_pair,hj,hj]
    exact h.1 _ _
  · intro u v
    rw [modelG_pair,modelG_pair,hpp,hpp]
    exact h.2.1 _ _
  · intro u hu
    rw [modelG_pair,hpp]
    exact h.2.2.1 _ (fun hz => hu (S.injective (hz.trans S.map_zero.symm)))
  · intro u v
    rw [modelG_pair,modelW_pair,hj,hpp]
    exact h.2.2.2 _ _


/-- The actual transported polar complex structure preserves the original
alternating form and has the original positive compatibility sign. -/
theorem transported_compatible (S : H ≃L[ℝ] V) (g : V →L[ℝ] V →L[ℝ] ℝ) (w : TwoForm V)
    (hs : ∀ u v, g u v = g v u) (hp : ∀ u, u ≠ 0 → 0 < g u u)
    (hN : ∀ u, (∀ v, w ![u,v] = 0) → u = 0) :
    let J := transportedJ S g w
    (∀ u v, w ![J u,J v] = w ![u,v]) ∧
    ∀ u, u ≠ 0 → 0 < w ![u,J u] := by
  let J := transportedJ S g w
  let P := transportedP S g w
  have h := transported_spec S g w hs hp hN
  have hSym (u v : V) : w ![u,J v] = w ![v,J u] :=
    (h.2.2 u v).trans
      (((h.2.1.2.1 u v).trans (hs u (P v))).trans (h.2.2 v u).symm)
  constructor
  · intro u v
    have hh := hSym (J u) v
    rw [h.1 u] at hh
    have hn : w ![v,-u] = -w ![v,u] := by
      rw [← twoFormFlat_apply w v (-u),← twoFormFlat_apply w v u,map_neg]
    exact hh.trans (hn.trans (twoForm_swap w u v).symm)
  · intro u hu
    rw [h.2.2 u u]
    exact h.2.1.2.2.1 u hu

end CannasHarness.Smooth.Ch13BundlePolarLinear
