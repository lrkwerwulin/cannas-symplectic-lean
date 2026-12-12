import CannasHarness.Chapter13VariableMetricPolar
/-! # Exact uniqueness of the native variable-metric polar factors
Scoped reproof/adaptation of archived BookPolarMetricUniqueness; all
missing root/factor dependencies are replaced by new checked constructions. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CannasHarness.Smooth.Ch13PolarMetricUniqueness
open Ch13PolarOperatorRoot Ch13PolarRootAlgebra Ch13FixedPolar Ch13VariableMetricPolar
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
/-- Uniqueness in the actual varying metric. The last premise is
g(JPu,v)=ω(u,v), the exact relation in the archived book proposition. -/
theorem metricPolar_unique (G W J P : Op F) (hG : SymmetricPositive G)
    (hW : SkewOp W) (hi : Function.Injective W)
    (hO : ∀ u v, metricPair G (J u) (J v) = metricPair G u v)
    (hS : ∀ u v, metricPair G (P u) v = metricPair G u (P v))
    (hP : ∀ u, u ≠ 0 → 0 < metricPair G (P u) u)
    (hJP : ∀ u v, metricPair G (J (P u)) v = inner ℝ (W u) v) :
    J = metricPolarJ G W ∧ P = metricPolarP G W := by
  let C := root G
  let K := C.inverse
  let B := normalizedSkew G W
  let j := C.comp (J.comp K)
  let p := C.comp (P.comp K)
  have hC := root_isInvertible G hG
  have hj (u : F) : j u = C (J (K u)) := rfl
  have hp (u : F) : p u = C (P (K u)) := rfl
  have hCK (u : F) : C (K u) = u := hC.self_apply_inverse u
  have hKC (u : F) : K (C u) = u := hC.inverse_apply_self u
  have hg (u v : F) : metricPair G u v = inner ℝ (C u) (C v) :=
    metricPair_eq_root_inner G hG u v
  have hGimp (u v : F) : inner ℝ (p u) v = metricPair G (P (K u)) (K v) := by
    rw [hg,hCK,hp]
  have hGimp' (u v : F) : inner ℝ u (p v) = metricPair G (K u) (P (K v)) := by
    rw [hg,hCK,hp]
  have hjO (u v : F) : inner ℝ (j u) (j v) = inner ℝ u v := calc
    _ = metricPair G (J (K u)) (J (K v)) := (hg _ _).symm
    _ = metricPair G (K u) (K v) := hO _ _
    _ = _ := by rw [hg,hCK,hCK]
  have hpS (u v : F) : inner ℝ (p u) v = inner ℝ u (p v) :=
    (hGimp u v).trans ((hS (K u) (K v)).trans (hGimp' u v).symm)
  have hpP : (∀ u : F, u ≠ 0 → 0 < inner ℝ (p u) u) := by
    intro u hu
    rw [hGimp]
    exact hP (K u) (fun h => hu ((hCK u).symm.trans ((congrArg C h).trans (C.map_zero))))
  have hjp (u : F) : j (p u) = B u := by
    apply ext_inner_right ℝ
    intro v
    have hKp : K (p u) = P (K u) := by rw [hp,hKC]
    calc
      _ = metricPair G (J (P (K u))) (K v) := by rw [hg,hCK,hj,hKp]
      _ = inner ℝ (W (K u)) (K v) := hJP _ _
      _ = _ := by
        have h := normalizedSkew_pair G W hG (K u) (K v)
        change inner ℝ (B (C (K u))) (C (K v)) = _ at h
        rw [hCK,hCK] at h
        exact h.symm
  obtain ⟨hej,hep⟩ := polar_unique B j p
    (normalizedSkew_skew G W hG hW) (normalizedSkew_injective G W hG hi)
    hjO ⟨hpS,hpP⟩ hjp
  constructor
  · apply ContinuousLinearMap.ext
    intro u
    apply hC.injective
    have hLeft : C (J u) = j (C u) := by rw [hj,hKC]
    have hRight : C (metricPolarJ G W u) = polarJ B (C u) := hC.self_apply_inverse _
    rw [hLeft,hRight,hej]
  · apply ContinuousLinearMap.ext
    intro u
    apply hC.injective
    have hLeft : C (P u) = p (C u) := by rw [hp,hKC]
    have hRight : C (metricPolarP G W u) = positiveFactor B (C u) :=
      hC.self_apply_inverse _
    rw [hLeft,hRight,hep]

end CannasHarness.Smooth.Ch13PolarMetricUniqueness
