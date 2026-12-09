import CannasHarness.BookPolarVariableMetric

/-! # Genuine uniqueness of polar factors for the variable metric
Cannas Proposition 12.6. Uniqueness is stated for the actual positive
factor and the real metric-orthogonal operator, not for a chosen
eigenbasis or a mere abstract predicate. This is the chart-gluing
uniqueness for the original compatible almost-complex structures. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace CannasHarness.BookPolarMetricUniqueness

open BookPolarSquareIFT BookPolarRootSmooth BookPolarFixedMetric BookPolarVariableMetric

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The two actual polar factors of a skew invertible operator are
uniquely characterized by the positive and orthogonal identities. -/
theorem fixedPolar_unique (A J P : Op F) (hA : SkewOp A) (hi : Function.Injective A)
    (hO : ∀ u v, inner ℝ (J u) (J v) = inner ℝ u v)
    (hS : ∀ u v, inner ℝ (P u) v = inner ℝ u (P v)) (hP : OperatorPositive P)
    (hJP : ∀ u, J (P u) = A u) :
    J = polarJ A ∧ P = canonicalRoot (normalOp A) := by
  have hN := normalOp_symmetricPositive A hA hi
  have hSq : P.comp P = normalOp A := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro v
    change inner ℝ (P (P u)) v = inner ℝ (normalOp A u) v
    rw [hS (P u) v,normalOp_pairing A hA,← hJP u,← hJP v,hO]
  have hEq := canonicalRoot_unique (normalOp A) P hN hSq hP
  refine ⟨?_,hEq⟩
  let Q := canonicalRoot (normalOp A)
  have hQ : Q.IsInvertible := canonicalRoot_isInvertible (normalOp A) hN
  apply ContinuousLinearMap.ext
  intro u
  let v := Q.inverse u
  have hv : Q v = u := hQ.self_apply_inverse u
  calc
    J u = J (Q v) := congrArg J hv.symm
    _ = A v := by
      change J (canonicalRoot (normalOp A) v) = _
      rw [← hEq]
      exact hJP v
    _ = polarJ A (Q v) := ((polarJ_spec A hA hi).2.2.1 v).symm
    _ = polarJ A u := congrArg (polarJ A) hv

/-- Uniqueness in the actual varying metric. The last premise is
g(JPu,v)=ω(u,v), the exact relation in the archived book proposition. -/
theorem metricPolar_unique (G W J P : Op F) (hG : SymmetricPositive G)
    (hW : SkewOp W) (hi : Function.Injective W)
    (hO : ∀ u v, metricPair G (J u) (J v) = metricPair G u v)
    (hS : ∀ u v, metricPair G (P u) v = metricPair G u (P v))
    (hP : ∀ u, u ≠ 0 → 0 < metricPair G (P u) u)
    (hJP : ∀ u v, metricPair G (J (P u)) v = inner ℝ (W u) v) :
    J = metricPolarJ G W ∧ P = metricPolarP G W := by
  let C := canonicalRoot G
  let K := C.inverse
  let B := normalizedSkew G W
  let j := C.comp (J.comp K)
  let p := C.comp (P.comp K)
  have hC := canonicalRoot_isInvertible G hG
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
  have hpP : OperatorPositive p := by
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
  obtain ⟨hej,hep⟩ := fixedPolar_unique B j p
    (normalizedSkew_skew G W hG hW) (normalizedSkew_injective G W hG hi)
    hjO hpS hpP hjp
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
    have hRight : C (metricPolarP G W u) = canonicalRoot (normalOp B) (C u) :=
      hC.self_apply_inverse _
    rw [hLeft,hRight,hep]

end CannasHarness.BookPolarMetricUniqueness
