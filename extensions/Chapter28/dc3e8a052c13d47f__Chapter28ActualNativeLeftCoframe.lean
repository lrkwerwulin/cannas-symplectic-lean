import CannasHarness.Chapter28CanonicalNativeIsotropyDerivative

/-! The actual native left-trivializing coframe of the ORIGINAL group,
not an additive replacement or a supplied Maurer-Cartan witness.
Left/right transport and inverse tangent equations are native mfderiv
identities on the unchanged original group. Smooth coordinate
coefficients are treated in the downstream module. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualNativeLeftCoframe
variable {D G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)

/-- Actual native tangent-to-unit coframe. No group chart or native
one-form is a premise. -/
def nativeLeftCoframe (g : G) : D →L[ℝ] D := mfderiv ID ID (fun x : G ↦ g⁻¹*x) g

/-- Actual inverse tangent transport, built from original left translation. -/
def nativeLeftTangent (g : G) : D →L[ℝ] D := mfderiv ID ID (fun x : G ↦ g*x) 1

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Literal native coframe normalization at the actual unit. -/
theorem nativeLeftCoframe_one : nativeLeftCoframe (D := D) (1 : G) = ContinuousLinearMap.id ℝ D := by
  have he : (fun x : G ↦ (1 : G)⁻¹*x) = id := funext fun x ↦ by simp
  unfold nativeLeftCoframe
  rw [he,mfderiv_id]
  rfl

/-- The original left-translation derivatives really invert the
constructed coframe; no inverse/connection matching is supplied. -/
theorem nativeLeftCoframe_tangent (g : G) :
    (nativeLeftCoframe (D := D) g).comp (nativeLeftTangent (D := D) g) = ContinuousLinearMap.id ℝ D := by
  have hL : MDifferentiableAt ID ID (fun x : G ↦ g*x) 1 :=
    (contMDiff_const.mul contMDiff_id : ContMDiff ID ID ∞ (fun x : G ↦ g*x)).mdifferentiableAt (by simp)
  have hR : MDifferentiableAt ID ID (fun x : G ↦ g⁻¹*x) (g*1) :=
    (contMDiff_const.mul contMDiff_id : ContMDiff ID ID ∞ (fun x : G ↦ g⁻¹*x)).mdifferentiableAt (by simp)
  have hComp := mfderiv_comp (1 : G) hR hL
  have he : ((fun x : G ↦ g⁻¹*x) ∘ (fun x : G ↦ g*x)) = id := funext fun x ↦ by simp
  change (mfderiv ID ID ((fun x : G ↦ g⁻¹*x) ∘ (fun x : G ↦ g*x)) 1 : D →L[ℝ] D) =
    (mfderiv ID ID (fun x : G ↦ g⁻¹*x) (g*1)).comp (nativeLeftTangent (D := D) g) at hComp
  rw [he,mfderiv_id,mul_one] at hComp
  exact hComp.symm

/-- The other native tangent inverse identity on the unchanged group. -/
theorem nativeLeftTangent_coframe (g : G) :
    (nativeLeftTangent (D := D) g).comp (nativeLeftCoframe (D := D) g) = ContinuousLinearMap.id ℝ D := by
  have hL : MDifferentiableAt ID ID (fun x : G ↦ g⁻¹*x) g :=
    (contMDiff_const.mul contMDiff_id : ContMDiff ID ID ∞ (fun x : G ↦ g⁻¹*x)).mdifferentiableAt (by simp)
  have hR : MDifferentiableAt ID ID (fun x : G ↦ g*x) (g⁻¹*g) :=
    (contMDiff_const.mul contMDiff_id : ContMDiff ID ID ∞ (fun x : G ↦ g*x)).mdifferentiableAt (by simp)
  have hComp := mfderiv_comp g hR hL
  have he : ((fun x : G ↦ g*x) ∘ (fun x : G ↦ g⁻¹*x)) = id := funext fun x ↦ by simp
  change (mfderiv ID ID ((fun x : G ↦ g*x) ∘ (fun x : G ↦ g⁻¹*x)) g : D →L[ℝ] D) =
    (mfderiv ID ID (fun x : G ↦ g*x) (g⁻¹*g)).comp (nativeLeftCoframe (D := D) g) at hComp
  rw [he,mfderiv_id,inv_mul_cancel] at hComp
  exact hComp.symm

/-- The actual native coframe is a continuous linear equivalence. -/
def nativeLeftCoframeEquiv (g : G) : D ≃L[ℝ] D :=
  { toLinearEquiv :=
      { toLinearMap := (nativeLeftCoframe (D := D) g).toLinearMap
        invFun := nativeLeftTangent (D := D) g
        left_inv := fun v ↦ congrArg (fun L : D →L[ℝ] D ↦ L v) (nativeLeftTangent_coframe (D := D) g)
        right_inv := fun v ↦ congrArg (fun L : D →L[ℝ] D ↦ L v) (nativeLeftCoframe_tangent (D := D) g) }
    continuous_toFun := (nativeLeftCoframe (D := D) g).continuous
    continuous_invFun := (nativeLeftTangent (D := D) g).continuous }

/-- Literal right-translation invariance for an ACTUAL original abelian
group, including right multiplication by disconnected stabilizer elements. -/
theorem nativeLeftCoframe_right_translation [IsMulCommutative G] (g h : G) :
    (nativeLeftCoframe (D := D) (g*h)).comp (mfderiv ID ID (fun x : G ↦ x*h) g) =
      nativeLeftCoframe (D := D) g := by
  have hR : MDifferentiableAt ID ID (fun x : G ↦ x*h) g :=
    (contMDiff_id.mul contMDiff_const : ContMDiff ID ID ∞ (fun x : G ↦ x*h)).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt ID ID (fun x : G ↦ (g*h)⁻¹*x) (g*h) :=
    (contMDiff_const.mul contMDiff_id : ContMDiff ID ID ∞ (fun x : G ↦ (g*h)⁻¹*x)).mdifferentiableAt (by simp)
  have hComp := mfderiv_comp g hL hR
  have he : ((fun x : G ↦ (g*h)⁻¹*x) ∘ (fun x : G ↦ x*h)) =
      (fun x : G ↦ g⁻¹*x) := by
    funext x
    change (g*h)⁻¹*(x*h) = g⁻¹*x
    rw [mul_inv_rev,mul_assoc,← mul_assoc g⁻¹ x h]
    calc
      h⁻¹*((g⁻¹*x)*h) = ((g⁻¹*x)*h)*h⁻¹ := mul_comm' _ _
      _ = g⁻¹*x := by rw [mul_assoc,mul_inv_cancel,mul_one]
  change (mfderiv ID ID ((fun x : G ↦ (g*h)⁻¹*x) ∘ (fun x : G ↦ x*h)) g : D →L[ℝ] D) =
    (nativeLeftCoframe (D := D) (g*h)).comp (mfderiv ID ID (fun x : G ↦ x*h) g) at hComp
  rw [he] at hComp
  exact hComp.symm

end CannasHarness.Chapter28ActualNativeLeftCoframe
