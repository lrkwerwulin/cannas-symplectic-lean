import CannasHarness.Chapter13FixedPolar

/-! # Native smooth polar construction with a genuinely varying metric
G is the actual positive metric pairing operator and W the actual
alternating pairing operator. Both are allowed to vary smoothly. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Smooth.Ch13VariableMetricPolar
open Ch13PolarOperatorRoot Ch13PolarRootAlgebra Ch13FixedPolar
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def metricPair (G : Op F) (u v : F) : ℝ := inner ℝ (G u) v

def normalizedSkew (G W : Op F) : Op F :=
  (root G).inverse.comp (W.comp (root G).inverse)

def metricPolarJ (G W : Op F) : Op F :=
  (root G).inverse.comp ((polarJ (normalizedSkew G W)).comp (root G))

def metricPolarP (G W : Op F) : Op F :=
  (root G).inverse.comp ((positiveFactor (normalizedSkew G W)).comp (root G))

theorem metricPair_eq_root_inner (G : Op F) (hG : SymmetricPositive G) (u v : F) :
    metricPair G u v = inner ℝ (root G u) (root G v) := by
  have h := root_square G hG
  have hs (u v : F) : inner ℝ (root G u) v = inner ℝ u (root G v) :=
    (root_positive G hG).1 u v
  change inner ℝ (G u) v = _
  calc
    inner ℝ (G u) v = inner ℝ (root G (root G u)) v :=
      congrArg (fun A : Op F => inner ℝ (A u) v) h.symm
    _ = _ := hs (root G u) v

theorem normalizedSkew_skew (G W : Op F) (hG : SymmetricPositive G) (hW : SkewOp W) :
    SkewOp (normalizedSkew G W) := by
  have hs (u v : F) : inner ℝ ((root G).inverse u) v = inner ℝ u ((root G).inverse v) :=
    inverse_symmetric (root G) (root_positive G hG).1 (root_isInvertible G hG) u v
  intro u v
  change inner ℝ ((root G).inverse (W ((root G).inverse u))) v =
    -inner ℝ u ((root G).inverse (W ((root G).inverse v)))
  rw [hs,hW,← hs]

theorem normalizedSkew_injective (G W : Op F) (hG : SymmetricPositive G)
    (hW : Function.Injective W) : Function.Injective (normalizedSkew G W) := by
  have hi := (root_isInvertible G hG).inverse.injective
  exact hi.comp (hW.comp hi)

/-- Exact original pairings in the root-isometric coordinate model. -/
theorem normalizedSkew_pair (G W : Op F) (hG : SymmetricPositive G) (u v : F) :
    inner ℝ (normalizedSkew G W (root G u)) (root G v) = inner ℝ (W u) v := by
  have hi := root_isInvertible G hG
  have hs (u v : F) : inner ℝ ((root G).inverse u) v = inner ℝ u ((root G).inverse v) :=
    inverse_symmetric (root G) (root_positive G hG).1 hi u v
  change inner ℝ ((root G).inverse (W ((root G).inverse (root G u)))) (root G v) = _
  rw [hi.inverse_apply_self,hs,hi.inverse_apply_self]

/-- All literal polar identities in the actual varying input metric.
In particular J²=-1 and ω(u,Jv)=g(Pu,v) is genuinely positive. -/
theorem metricPolar_spec (G W : Op F) (hG : SymmetricPositive G)
    (hW : SkewOp W) (hiW : Function.Injective W) :
    (∀ u : F, metricPolarJ G W (metricPolarJ G W u) = -u) ∧
    (∀ u v : F, metricPair G (metricPolarJ G W u) (metricPolarJ G W v) = metricPair G u v) ∧
    (∀ u v : F, metricPair G (metricPolarP G W u) v = metricPair G u (metricPolarP G W v)) ∧
    (∀ u : F, u ≠ 0 → 0 < metricPair G (metricPolarP G W u) u) ∧
    (∀ u v : F, metricPair G (metricPolarJ G W (metricPolarP G W u)) v = inner ℝ (W u) v) ∧
    ∀ u v : F, inner ℝ (W u) (metricPolarJ G W v) = metricPair G (metricPolarP G W u) v := by
  let C := root G
  let B := normalizedSkew G W
  let j := polarJ B
  let p := positiveFactor B
  let J := metricPolarJ G W
  let P := metricPolarP G W
  have hc := root_isInvertible G hG
  have hb := normalOp_positive B (normalizedSkew_skew G W hG hW) (normalizedSkew_injective G W hG hiW)
  have hp : SymmetricPositive p := root_positive (normalOp B) hb
  have hps (u v : F) : inner ℝ (p u) v = inner ℝ u (p v) := hp.1 u v
  have hj := polarJ_spec B (normalizedSkew_skew G W hG hW) (normalizedSkew_injective G W hG hiW)
  have hJ (u : F) : C (J u) = j (C u) := hc.self_apply_inverse _
  have hP (u : F) : C (P u) = p (C u) := hc.self_apply_inverse _
  have hg (u v : F) : metricPair G u v = inner ℝ (C u) (C v) := metricPair_eq_root_inner G hG u v
  have hw (u v : F) : inner ℝ (B (C u)) (C v) = inner ℝ (W u) v := normalizedSkew_pair G W hG u v
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro u
    apply hc.injective
    rw [hJ,hJ,hj.1,map_neg]
  · intro u v
    rw [hg,hg,hJ,hJ]
    exact hj.2.1 _ _
  · intro u v
    rw [hg,hg,hP,hP]
    exact hps _ _
  · intro u hu
    rw [hg,hP]
    exact hp.2 _ (fun hz => hu (hc.injective (hz.trans C.map_zero.symm)))
  · intro u v
    rw [hg,hJ,hP,← hw,hj.2.2.1]
  · intro u v
    rw [← hw,hg,hJ,hP]
    exact hj.2.2.2 _ _

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- C∞ dependence on the actual varying metric and alternating operators. -/
theorem metricPolarJ_contDiffOn {s : Set X} {G W : X → Op F}
    (hG : ContDiffOn ℝ ∞ G s) (hW : ContDiffOn ℝ ∞ W s)
    (hPos : ∀ x ∈ s, SymmetricPositive (G x)) (hSkew : ∀ x ∈ s, SkewOp (W x))
    (hiW : ∀ x ∈ s, Function.Injective (W x)) :
    ContDiffOn ℝ ∞ (fun x => metricPolarJ (G x) (W x)) s := by
  have hC := root_contDiffOn hG hPos
  have hK := inverse_root_contDiffOn hG hPos
  have hB : ContDiffOn ℝ ∞ (fun x => normalizedSkew (G x) (W x)) s := hK.clm_comp (hW.clm_comp hK)
  have hj := polarJ_contDiffOn hB
    (fun x hx => normalizedSkew_skew (G x) (W x) (hPos x hx) (hSkew x hx))
    (fun x hx => normalizedSkew_injective (G x) (W x) (hPos x hx) (hiW x hx))
  exact hK.clm_comp (hj.clm_comp hC)

end CannasHarness.Smooth.Ch13VariableMetricPolar
