import CannasHarness.CodexAIGCChapter25NativeHopfSphereDiffeomorph

/-! Actual outward unit-sphere area on the exact target of the
accepted Hopf quadratic map; the ambient polynomial identity needed
for the curvature comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff
open CannasHarness.Smooth.Ch11Sphere

namespace CannasHarness.Smooth.Ch25Hopf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def twoLinearProd (l m : E →L[ℝ] ℝ) : E [×2]→L[ℝ] ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 2 ℝ).compContinuousLinearMap ![l,m]

private theorem twoLinearProd_eval (l m : E →L[ℝ] ℝ) (v : Fin 2 → E) :
    twoLinearProd l m v = l (v 0) * m (v 1) := by
  simp [twoLinearProd,List.ofFn_succ]

private def hopfCoordWedge (l m : E →L[ℝ] ℝ) : E [⋀^Fin 2]→L[ℝ] ℝ where
  toContinuousMultilinearMap := twoLinearProd l m - twoLinearProd m l
  map_eq_zero_of_eq' := by
    intro v i j hp hn
    change twoLinearProd l m v - twoLinearProd m l v = 0
    rw [twoLinearProd_eval,twoLinearProd_eval]
    fin_cases i <;> fin_cases j
    · exact (hn rfl).elim
    · change v 0 = v 1 at hp
      simp [hp,mul_comm]
    · change v 1 = v 0 at hp
      simp [hp,mul_comm]
    · exact (hn rfl).elim

private theorem hopfCoordWedge_eval (l m : E →L[ℝ] ℝ) (u v : E) :
    hopfCoordWedge l m ![u,v] = l u * m v - m u * l v := by
  change twoLinearProd l m ![u,v] - twoLinearProd m l ![u,v] = _
  rw [twoLinearProd_eval,twoLinearProd_eval]
  rfl

local notation "A₂" => HopfS2Ambient
local notation "V₂" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓡 2
local notation "J₂" => 𝓘(ℝ,A₂)

private abbrev x₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
private abbrev x₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
private abbrev x₂ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)

/-- The actual Cartesian determinant contracted with the point. -/
def hopfOutwardAmbientArea (p : A₂) : A₂ [⋀^Fin 2]→L[ℝ] ℝ :=
  (p 0) • hopfCoordWedge x₁ x₂ +
  (p 1) • hopfCoordWedge x₂ x₀ +
  (p 2) • hopfCoordWedge x₀ x₁

theorem hopfOutwardAmbientArea_eval (p u v : A₂) :
    hopfOutwardAmbientArea p ![u,v] =
      p 0 * (u 1 * v 2 - u 2 * v 1) +
      p 1 * (u 2 * v 0 - u 0 * v 2) +
      p 2 * (u 0 * v 1 - u 1 * v 0) := by
  simp only [hopfOutwardAmbientArea,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul,hopfCoordWedge_eval]
  rfl

/-- The outward area on the *literal* target sphere. -/
def hopfOutwardArea : Form V₂ HopfS2 2 :=
  Form.pullback (E := V₂) (fun p : HopfS2 ↦ p.val) (hopfOutwardAmbientArea : Form A₂ A₂ 2)

theorem hopfOutwardArea_eval (p : HopfS2) (u v : TangentSpace I₂ p) :
    Form.eval₂ hopfOutwardArea p u v =
      hopfOutwardAmbientArea p.val
        ![mfderiv I₂ J₂ (fun q : HopfS2 ↦ q.val) p u,
          mfderiv I₂ J₂ (fun q : HopfS2 ↦ q.val) p v] := by
  let D := mfderiv I₂ J₂ (fun q : HopfS2 ↦ q.val) p
  change hopfOutwardAmbientArea p.val (D ∘ ![u,v]) =
    hopfOutwardAmbientArea p.val ![D u,D v]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Exact real polynomial identity for the quadratic map's
Cartesian determinant, including the radial terms. They will vanish
using the actual tangent inclusion, not an assumed horizontal lift. -/
theorem hopfQuadraticDetIdentity
    (a b c d e f g h i j k l : ℝ) :
    let N := a*a+b*b+c*c+d*d
    let pu := a*e+b*f+c*g+d*h
    let pv := a*i+b*j+c*k+d*l
    let Jpu := a*g-c*e+b*h-d*f
    let Jpv := a*k-c*i+b*l-d*j
    let Juv := e*k-g*i+f*l-h*j
    let q₀ := 2*(a*b+c*d)
    let q₁ := 2*(a*d-c*b)
    let q₂ := a*a+c*c-b*b-d*d
    let u₀ := 2*(e*b+a*f+g*d+c*h)
    let u₁ := 2*(e*d+a*h-g*b-c*f)
    let u₂ := 2*(a*e+c*g-b*f-d*h)
    let v₀ := 2*(i*b+a*j+k*d+c*l)
    let v₁ := 2*(i*d+a*l-k*b-c*j)
    let v₂ := 2*(a*i+c*k-b*j-d*l)
    q₀*(u₁*v₂-u₂*v₁)+q₁*(u₂*v₀-u₀*v₂)+q₂*(u₀*v₁-u₁*v₀) =
      4*N*(N*Juv - pu*Jpv + pv*Jpu) := by
  dsimp only
  ring

end CannasHarness.Smooth.Ch25Hopf
