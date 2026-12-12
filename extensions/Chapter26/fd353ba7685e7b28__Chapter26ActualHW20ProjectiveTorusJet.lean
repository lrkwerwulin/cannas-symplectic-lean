import CannasHarness.Chapter26ActualHW20ProjectiveTorusAction

/-! Native projective coordinate-torus infinitesimal action. The book uses
radian curves exp(it a_j); its period-one parametrization has derivative
2π a_j. Both are linked to the same actual product-Circle tangent. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Complex ContinuousLinearMap
open scoped Manifold ContDiff BigOperators Matrix InnerProductSpace ComplexConjugate
open scoped CannasHarness.Smooth.Ch25HW19Weights
namespace CannasHarness.Smooth.Ch26HW20Hopf
open Ch25HW19Weights CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet

variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "A" => EuclideanSpace ℂ (Fin n)
local notation "E" => EuclideanSpace ℂ N
local notation "T" => (N → Circle)
local notation "B" => CircleProductModel N
local notation "Iᵀ" => 𝓘(ℝ,B)
local notation "Iᴬ" => 𝓘(ℝ,A)
local notation "P" => (Fin n → ℂ)
local notation "IP" => inner ℂ

def bookProjectiveTorusAngle (a : N → ℝ) (t : ℝ) : T :=
  fun j => Circle.exp (t * a j)

theorem bookProjectiveTorusAngle_zero (a : N → ℝ) : bookProjectiveTorusAngle a 0 = 1 := by
  funext j
  change Circle.exp (0 * a j) = 1
  rw [zero_mul,Circle.exp_zero]

def bookProjectiveTorusAngleOrbit (i : N) (a : N → ℝ) (w : A) (t : ℝ) : A :=
  (bookProjectiveTorusAction i).action (bookProjectiveTorusAngle a t) w

def bookProjectiveTorusAngleJet (i : N) (a : N → ℝ) (w : A) : A :=
  WithLp.toLp 2 (fun j => ((a (i.succAbove j) - a i : ℝ) : ℂ) * Complex.I * w j)

theorem bookProjectiveTorusAngleOrbit_apply (i : N) (a : N → ℝ) (w : A)
    (t : ℝ) (j : Fin n) :
    bookProjectiveTorusAngleOrbit i a w t j =
      Complex.exp (((t * (a (i.succAbove j) - a i) : ℝ) : ℂ) * Complex.I) * w j := by
  rw [bookProjectiveTorusAngleOrbit,bookProjectiveTorusAction_apply,bookProjectivePhase_apply]
  change ((Circle.exp (t * a (i.succAbove j)) / Circle.exp (t * a i) : Circle) : ℂ) * w j = _
  rw [← Circle.exp_sub,← mul_sub,Circle.coe_exp]

theorem bookProjectiveTorusAngleOrbit_hasDerivAt (i : N) (a : N → ℝ) (w : A) :
    HasDerivAt (bookProjectiveTorusAngleOrbit i a w) (bookProjectiveTorusAngleJet i a w) 0 := by
  let F : ℝ → P := fun t j => bookProjectiveTorusAngleOrbit i a w t j
  let D : P := fun j => ((a (i.succAbove j) - a i : ℝ) : ℂ) * Complex.I * w j
  let L : P →L[ℝ] A :=
    (WithLp.linearEquiv 2 ℝ P).symm.toLinearMap.toContinuousLinearMap
  have h : HasFDerivAt F (toSpanSingleton ℝ D) 0 := by
    apply hasFDerivAt_pi'.mpr
    intro j
    have he : (fun t => F t j) =
        fun t : ℝ => Complex.exp (((t * (a (i.succAbove j) - a i) : ℝ) : ℂ) * Complex.I) *
          w j := funext (fun t => bookProjectiveTorusAngleOrbit_apply i a w t j)
    rw [he,comp_toSpanSingleton]
    have hd : HasDerivAt (fun t : ℝ => t * (a (i.succAbove j) - a i))
        (a (i.succAbove j) - a i) 0 := by
      simpa only [id_eq,one_mul] using (hasDerivAt_id (0:ℝ)).mul_const (a (i.succAbove j) - a i)
    simpa only [D,proj_apply,zero_mul,ofReal_zero,Complex.exp_zero,one_mul] using
      ((hd.ofReal_comp.mul_const Complex.I).cexp.mul_const (w j)).hasFDerivAt
  have h' : HasDerivAt F D 0 := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul] using h.hasDerivAt
  change HasDerivAt (L ∘ F) (L D) 0
  exact (L.hasFDerivAt (x := F 0)).comp_hasDerivAt 0 h' 

private theorem bookNativeOrbitAngle_calibrate (F : T → A) (hF : ContMDiff Iᵀ Iᴬ ∞ F)
    (a : N → ℝ) (v : A) (hv : HasDerivAt (F ∘ bookProjectiveTorusAngle a) v 0) :
    (mfderiv Iᵀ Iᴬ F 1 : B →L[ℝ] A) (actualNativeRadianTangent a) = v := by
  let e : ℝ → T := bookProjectiveTorusAngle a
  let q : B := actualNativeRadianTangent a
  let L : B →L[ℝ] A := mfderiv Iᵀ Iᴬ F 1
  have he : HasMFDerivAt 𝓘(ℝ,ℝ) Iᵀ e 0 (toSpanSingleton ℝ q) :=
    actualNativeRadianTangent_initialDerivative a
  have hf : HasMFDerivAt Iᵀ Iᴬ F (e 0) L := by
    have h₀ : e 0 = 1 := bookProjectiveTorusAngle_zero a
    rw [h₀]
    exact (hF.mdifferentiableAt (x := (1:T)) (by simp)).hasMFDerivAt
  have hpath : HasMFDerivAt 𝓘(ℝ,ℝ) Iᴬ (F ∘ e) 0 (L.comp (toSpanSingleton ℝ q)) :=
    hf.comp (0:ℝ) he
  rw [ContinuousLinearMap.comp_toSpanSingleton] at hpath
  have hdiff : HasFDerivAt (F ∘ e) (toSpanSingleton ℝ (L q)) 0 := hpath.hasFDerivAt
  have hDeriv : HasDerivAt (F ∘ e) (L q) 0 := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul] using hdiff.hasDerivAt
  change L q = v
  exact hDeriv.unique hv

set_option maxHeartbeats 350000 in
private theorem bookNativeSmoothActionAngle_calibrate (ψ : SmoothAction B T A A)
    (a : N → ℝ) (w v : A)
    (hv : HasDerivAt (fun t : ℝ => ψ.action (bookProjectiveTorusAngle a t) w) v 0) :
    ψ.fundamental (actualNativeRadianTangent a) w = v := by
  let F : T → A := fun g => ψ.action g w
  have hin : ContMDiff Iᵀ (Iᵀ.prod Iᴬ) ∞ (fun g : T => (g,w)) :=
    (contMDiff_id : ContMDiff Iᵀ Iᵀ ∞ (@id T)).prodMk
      (contMDiff_const : ContMDiff Iᵀ Iᴬ ∞ (fun _ : T => w))
  have hF : ContMDiff Iᵀ Iᴬ ∞ F := ψ.smooth.comp hin
  change (mfderiv Iᵀ Iᴬ F 1 : B →L[ℝ] A) (actualNativeRadianTangent a) = _
  exact bookNativeOrbitAngle_calibrate (n := n) F hF a v hv

set_option maxHeartbeats 350000 in
/-- Genuine native action derivative at the identity, in book radians. -/
theorem bookProjectiveTorus_fundamental_radian (i : N) (a : N → ℝ) (w : A) :
    (bookProjectiveTorusAction i).fundamental (actualNativeRadianTangent a) w =
      bookProjectiveTorusAngleJet i a w :=
  bookNativeSmoothActionAngle_calibrate (n := n) (bookProjectiveTorusAction i) a w
    (bookProjectiveTorusAngleJet i a w) (bookProjectiveTorusAngleOrbit_hasDerivAt i a w)

theorem bookNativeRadianTangent_coords_inverse (X : B) :
    actualNativeRadianTangent (actualBookRadianCoords N X) = X := by
  obtain ⟨a,rfl⟩ := (actualStockPeriodExponentialJet_bijective (K := N)).2 X
  have hn : (2*Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  rw [actualBookRadianCoords_on_periodJet,actualNativeRadianTangent,smul_smul,
    inv_mul_cancel₀ hn,one_smul]

theorem bookProjectiveTorus_fundamental (i : N) (X : B) (w : A) :
    (bookProjectiveTorusAction i).fundamental X w =
      bookProjectiveTorusAngleJet i (actualBookRadianCoords N X) w := by
  rw [← bookProjectiveTorus_fundamental_radian,bookNativeRadianTangent_coords_inverse]

/-- In period-one stock coordinates, unlike radians, the true jet
has the full 2π factor in every effective angular direction. -/
theorem bookProjectiveTorus_fundamental_periodOne (i : N) (a : N → ℝ) (w : A) :
    (bookProjectiveTorusAction i).fundamental (actualStockPeriodExponentialJet a) w =
      bookProjectiveTorusAngleJet i ((2 * Real.pi) • a) w := by
  rw [bookProjectiveTorus_fundamental,actualBookRadianCoords_on_periodJet]

theorem bookProjectiveTorus_center_fundamental_zero (i : N) (c : ℝ) (w : A) :
    (bookProjectiveTorusAction i).fundamental (actualNativeRadianTangent (fun _ => c)) w = 0 := by
  rw [bookProjectiveTorus_fundamental_radian]
  apply PiLp.ext
  intro j
  change (((c-c : ℝ) : ℂ) * Complex.I * w j) = 0
  simp

private def rayToPi : E →L[ℂ] (N → ℂ) :=
  (WithLp.linearEquiv 2 ℂ (N → ℂ)).toLinearMap.toContinuousLinearMap

private def rayFromPi : (N → ℂ) →L[ℂ] E :=
  (WithLp.linearEquiv 2 ℂ (N → ℂ)).symm.toLinearMap.toContinuousLinearMap

/-- The actual homogeneous generator of independently rotating each original coordinate. -/
def bookProjectiveTorusRayGenerator (a : N → ℝ) : E →L[ℂ] E :=
  rayFromPi.comp ((ContinuousLinearMap.mul ℂ (N → ℂ) (fun j => (a j : ℂ) * Complex.I)).comp
    rayToPi)

theorem bookProjectiveTorusRayGenerator_apply (a : N → ℝ) (z : E) (j : N) :
    bookProjectiveTorusRayGenerator a z j = (a j : ℂ) * Complex.I * z j := rfl

theorem bookProjectiveTorusRayGenerator_skew (a : N → ℝ) (z v : E) :
    IP (bookProjectiveTorusRayGenerator a z) v = -IP z (bookProjectiveTorusRayGenerator a v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,Complex.star_def,bookProjectiveTorusRayGenerator_apply,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem bookProjectiveTorusRayGenerator_actual_projection (i : N) (a : N → ℝ)
    (z : E) (hi : z i ≠ 0) :
    fderiv ℝ (bookDehomog i) z (bookProjectiveTorusRayGenerator a z) =
      bookProjectiveTorusAngleJet i a (bookDehomog i z) := by
  apply PiLp.ext
  intro j
  rw [fderiv_bookDehomog_real_eval i z _ hi,bookProjectiveTorusRayGenerator_apply,
    bookProjectiveTorusRayGenerator_apply]
  change ((a (i.succAbove j) : ℂ) * Complex.I * z (i.succAbove j) * z i -
    z (i.succAbove j) * ((a i : ℂ) * Complex.I * z i)) / (z i)^2 =
    ((a (i.succAbove j) - a i : ℝ) : ℂ) * Complex.I * bookDehomog i z j
  rw [bookDehomog_apply,Complex.ofReal_sub]
  field_simp [hi]

#print axioms bookProjectiveTorusAngleOrbit_hasDerivAt
#print axioms bookProjectiveTorus_fundamental
#print axioms bookProjectiveTorus_fundamental_periodOne
#print axioms bookProjectiveTorus_center_fundamental_zero
#print axioms bookProjectiveTorusRayGenerator_skew
#print axioms bookProjectiveTorusRayGenerator_actual_projection
end CannasHarness.Smooth.Ch26HW20Hopf
