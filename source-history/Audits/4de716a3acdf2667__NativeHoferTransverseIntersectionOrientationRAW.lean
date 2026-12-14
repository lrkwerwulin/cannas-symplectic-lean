import CannasHarness.Chapter11HoferNativeActualTransverseIntersectionOrientation

/-! Literal ordered coordinate columns and true positive-coordinate
determinant sign at the original transverse intersection. -/
set_option autoImplicit false
set_option warningAsError true
open Function Manifold Module
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeBoundary
open CannasHarness.Smooth.Ch11HoferNativeIntersection
open CannasHarness.Smooth.Ch30ActualTopWedge
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => ModelWithCorners.prod IR IE

theorem rawHoferActualTransverseIntersectionDeterminantPlusOne
    (hDim : Module.finrank ℝ E=3)
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (hR : IsReebVectorField α R)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)= -w)
    (hSym : ∀ p v w,Form.eval₁ α p v=0→Form.eval₁ α p w=0→
      Form.eval₂ (Form.exteriorDerivative α) p v (J p w)=
        Form.eval₂ (Form.exteriorDerivative α) p w (J p v))
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (a b : P→ℝ) (u v : P→M) (x y : P)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b y)
    (hu : MDifferentiableAt IP IE u x) (hv : MDifferentiableAt IP IE v y)
    (hCRu : CylindricalCRAt α R (J (u x)) u a x)
    (hCRv : CylindricalCRAt α R (J (v y)) v b y)
    (hSame : (a x,u x)=(b y,v y))
    (hU : Injective (mfderiv IP IV (fun s=>(a s,u s)) x))
    (hV : Injective (mfderiv IP IV (fun s=>(b s,v s)) y))
    (hTr : Disjoint (mfderiv IP IV (fun s=>(a s,u s)) x).toLinearMap.range
      (mfderiv IP IV (fun s=>(b s,v s)) y).toLinearMap.range)
    (base : Basis (Fin 2×Bool) ℝ (ℝ×E))
    (hBase : 0<actualNormalizedPairedTopWedge
      (nativeHoferActualSymplectizationTangentPairing α (a x) (u x)) base) :
    let D : P→L[ℝ](ℝ×E) := mfderiv IP IV (fun s=>(a s,u s)) x
    let F : P→L[ℝ](ℝ×E) := mfderiv IP IV (fun s=>(b s,v s)) y
    let T : Fin 2×Bool→(ℝ×E) := fun i=>
      if i.1=0 then if i.2 then D (0,1) else D (1,0)
      else if i.2 then F (0,1) else F (1,0)
    let d := Matrix.det (base.toMatrix T)
    0<d ∧ (if 0<d then (1:ℤ) else if d<0 then -1 else 0)=1 :=
  (actual_native_hofer_transverse_two_lifted_CR_disks_have_positive_orientation hDim α R J hR
    hJ hJ₂ hSym hPos a b u v x y ha hb hu hv hCRu hCRv hSame hU hV hTr).2.2.1 base hBase
end

#print axioms rawHoferActualTransverseIntersectionDeterminantPlusOne
#print axioms native_hofer_actual_symplectization_tangent_pairing_apply
