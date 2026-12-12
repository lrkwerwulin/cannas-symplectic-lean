import CannasHarness.Chapter26ActualHW20HomogeneousCurvature
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Comparison on the round unit sphere using the genuine tangent map of
its native stereographic manifold, not an arbitrarily supplied tangent pair. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Module Manifold Complex ContinuousAlternatingMap
open scoped InnerProductSpace ComplexConjugate ContDiff Manifold Matrix
namespace CannasHarness.Smooth.Ch26HW20Hopf

variable {ι : Type} [Fintype ι]

/-- The literal coefficient expression of the textbook's flat
sum of dx_j wedge dy_j in the complex coordinate identification. -/
def bookStandardOmegaEval (u v : EuclideanSpace ℂ ι) : ℝ :=
  ∑ j, ((u j).re*(v j).im - (u j).im*(v j).re)

theorem bookStandardOmegaEval_eq_inner (u v : EuclideanSpace ℂ ι) :
    (inner ℂ u v).im = bookStandardOmegaEval u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Complex.im_sum]
  unfold bookStandardOmegaEval
  apply Finset.sum_congr rfl
  intro j _
  change (v j * star (u j)).im = _
  rw [Complex.star_def,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

abbrev RoundC (n : ℕ) := EuclideanSpace ℂ (Fin (n+1))
abbrev BookRoundSphere (n : ℕ) := sphere (0 : RoundC n) 1

local instance roundRealInner (n : ℕ) : InnerProductSpace ℝ (RoundC n) :=
  InnerProductSpace.rclikeToReal ℂ (RoundC n)

local instance roundRealDim (n : ℕ) :
    Fact (finrank ℝ (RoundC n) = (2*n+1)+1) := ⟨by
  rw [finrank_real_of_complex,finrank_euclideanSpace, Fintype.card_fin]
  omega⟩

def bookSphereInclD (n : ℕ) (p : BookRoundSphere n) :
    TangentSpace (𝓡 (2*n+1)) p →L[ℝ] RoundC n :=
  mfderiv (𝓡 (2*n+1)) 𝓘(ℝ,RoundC n)
    ((↑) : BookRoundSphere n → RoundC n) p

theorem bookSphereInclD_real_orthogonal (n : ℕ) (p : BookRoundSphere n)
    (u : TangentSpace (𝓡 (2*n+1)) p) :
    (inner ℂ (p : RoundC n) (bookSphereInclD n p u)).re = 0 := by
  have hu : bookSphereInclD n p u ∈ (bookSphereInclD n p).range := ⟨u,rfl⟩
  rw [bookSphereInclD,range_mfderiv_coe_sphere] at hu
  exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu :
    inner ℝ (p : RoundC n) (bookSphereInclD n p u) = 0)

def unitSphereHomogeneousFS (n : ℕ) (p : BookRoundSphere n) :
    TangentSpace (𝓡 (2*n+1)) p [⋀^Fin 2]→L[ℝ] ℂ :=
  (homogeneousFS (p : RoundC n)).compContinuousLinearMap (bookSphereInclD n p)

theorem bookRoundSphere_norm_sq (n : ℕ) (p : BookRoundSphere n) :
    bookSquareNorm (p : RoundC n) = 1 := by
  rw [bookSquareNorm,mem_sphere_zero_iff_norm.mp p.2,one_pow]

/-- The homogeneous i/2 mixed curvature restricts, with exactly the
book normalization, to the flat standard symplectic form on every true
tangent pair of the unit sphere. -/
theorem homework20_2_actual_ambient_restriction (n : ℕ) (p : BookRoundSphere n)
    (u v : TangentSpace (𝓡 (2*n+1)) p) :
    unitSphereHomogeneousFS n p ![u,v] =
      (bookStandardOmegaEval (bookSphereInclD n p u) (bookSphereInclD n p v) : ℂ) := by
  let D := bookSphereInclD n p
  have hfun : D ∘ ![u,v] = ![D u,D v] := by
    funext i
    fin_cases i <;> rfl
  rw [unitSphereHomogeneousFS, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change homogeneousFS (p : RoundC n) (D ∘ ![u,v]) = _
  rw [hfun, homogeneousFS_eval_unit_hyperplane _ _ _ (bookRoundSphere_norm_sq n p)
    (bookSphereInclD_real_orthogonal n p u) (bookSphereInclD_real_orthogonal n p v),
    bookStandardOmegaEval_eq_inner]

/-- The ambient Hamiltonian scalar used in the printed statement has
the exact unit sphere as its zero set. This is not a new Hamiltonian
circle-action proof. -/
def bookRoundMoment (n : ℕ) (z : RoundC n) : ℝ :=
  -(1/2) * bookSquareNorm z + 1/2

theorem bookRoundMoment_zero_iff (n : ℕ) (z : RoundC n) :
    bookRoundMoment n z = 0 ↔ z ∈ sphere (0 : RoundC n) 1 := by
  rw [mem_sphere_zero_iff_norm,bookRoundMoment,bookSquareNorm]
  constructor
  · intro hz
    nlinarith [norm_nonneg z]
  · intro hz
    rw [hz]
    norm_num

#print axioms bookStandardOmegaEval_eq_inner
#print axioms bookSphereInclD_real_orthogonal
#print axioms homework20_2_actual_ambient_restriction
#print axioms bookRoundMoment_zero_iff
end CannasHarness.Smooth.Ch26HW20Hopf
