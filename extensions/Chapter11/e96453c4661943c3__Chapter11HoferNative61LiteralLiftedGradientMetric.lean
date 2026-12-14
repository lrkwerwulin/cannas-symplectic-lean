import CannasHarness.Chapter11HoferNativeBubbleActualGradient

/-! The actual squared lifted gradient in the Euclidean source
columns and the product target metric from the contact data:
the height square, contact one-form square, and dα(πv,Jπv).
This is not the maximum of coordinate-column norms. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Manifold Bundle
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

def nativeHofer61LiftedLengthSq
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (p : M) (v : ℝ×E) : ℝ :=
  v.1^2+(Form.eval₁ α p v.2)^2+
    Form.eval₂ (Form.exteriorDerivative α) p (reebProjection α R p v.2)
      (J p (reebProjection α R p v.2))

def nativeHofer61ActualLiftedColumn (u : P→M) (a : P→ℝ) (z v : P) : ℝ×E :=
  (fderiv ℝ a z v,mfderiv IP IE u z v)

def nativeHofer61ActualLiftedGradientSq
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (u : P→M) (a : P→ℝ) (z : P) : ℝ :=
  nativeHofer61LiftedLengthSq α R J (u z) (nativeHofer61ActualLiftedColumn u a z domainS)+
  nativeHofer61LiftedLengthSq α R J (u z) (nativeHofer61ActualLiftedColumn u a z domainT)

def nativeHofer61ActualLiftedGradient
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (u : P→M) (a : P→ℝ) (z : P) : ℝ :=
  Real.sqrt (nativeHofer61ActualLiftedGradientSq α R J u a z)

private def native61ContactCovector (α : Form E M 1) (p : M) : E→L[ℝ]ℝ :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm (α p)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem native61ContactCovector_apply (α : Form E M 1) (p : M) (w : E) :
    native61ContactCovector α p w=Form.eval₁ α p w := by
  change α p (fun _=>w)=α p ![w]
  congr 1
  funext i
  fin_cases i
  rfl

private def native61AltBilinear (B : E [⋀^Fin 2]→L[ℝ]ℝ) : E→L[ℝ](E→L[ℝ]ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    B.curryLeft

private theorem native61AltBilinear_apply (B : E [⋀^Fin 2]→L[ℝ]ℝ) (v w : E) :
    native61AltBilinear B v w=B ![v,w] := by
  change B.curryLeft v (fun _=>w)=B ![v,w]
  rw [ContinuousAlternatingMap.curryLeft_apply_apply]
  have he : Matrix.vecCons v (fun _ : Fin 1=>w)=![v,w] := by
    funext i
    fin_cases i <;> rfl
  rw [he]

private theorem native61LengthSq_in_bilinear_terms
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (p : M) (v : ℝ×E) :
    nativeHofer61LiftedLengthSq α R J p v=
      v.1^2+(native61ContactCovector α p v.2)^2+
        native61AltBilinear (E:=E) (Form.exteriorDerivative α p) (reebProjection α R p v.2)
          (J p (reebProjection α R p v.2)) := by
  rw [native61ContactCovector_apply,native61AltBilinear_apply (E:=E)]
  rfl

theorem native_hofer_61_lifted_metric_sq_rotated_columns
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E) (p : M)
    (v w : ℝ×E) (x y : ℝ) :
    nativeHofer61LiftedLengthSq α R J p (x•v+y•w)+
      nativeHofer61LiftedLengthSq α R J p ((-y)•v+x•w)=
      (x^2+y^2)*(nativeHofer61LiftedLengthSq α R J p v+nativeHofer61LiftedLengthSq α R J p w) := by
  simp only [native61LengthSq_in_bilinear_terms]
  let A := native61ContactCovector α p
  let B := native61AltBilinear (E:=E) (Form.exteriorDerivative α p)
  let Q := reebProjection α R p
  let j := J p
  change (x*v.1+y*w.1)^2+(A (x•v.2+y•w.2))^2+
    B (Q (x•v.2+y•w.2)) (j (Q (x•v.2+y•w.2)))+
      (((-y)*v.1+x*w.1)^2+(A ((-y)•v.2+x•w.2))^2+
    B (Q ((-y)•v.2+x•w.2)) (j (Q ((-y)•v.2+x•w.2))))=_
  change _=(x^2+y^2)*
    (v.1^2+(A v.2)^2+B (Q v.2) (j (Q v.2))+(w.1^2+(A w.2)^2+B (Q w.2) (j (Q w.2))))
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  ring

theorem native_hofer_61_lifted_metric_sq_positive_on_actual_nonzero_fiber
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E)
    (hPos : ∀ p w,Form.eval₁ α p w=0→w≠0→
       0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (p : M) (v : ℝ×E) :
    0≤nativeHofer61LiftedLengthSq α R J p v ∧
      (v≠0→0<nativeHofer61LiftedLengthSq α R J p v) := by
  let c := Form.eval₁ α p v.2
  let w := reebProjection α R p v.2
  let T := Form.eval₂ (Form.exteriorDerivative α) p w (J p w)
  let B := native61AltBilinear (E:=E) (Form.exteriorDerivative α p)
  change 0≤v.1^2+c^2+T ∧ (v≠0→0<v.1^2+c^2+T)
  by_cases hw : w=0
  · have hT : T=0 := by
      have h1 : T=B w (J p w) := (native61AltBilinear_apply (E:=E) (Form.exteriorDerivative α p) w (J p w)).symm
      rw [h1,hw,map_zero,zero_apply]
    rw [hT,add_zero]
    refine ⟨add_nonneg (sq_nonneg _) (sq_nonneg _),?_⟩
    intro hv
    by_cases hx : v.1=0
    · have hc : c≠0 := by
        intro h
        have hW : v.2-c • (show E from R.atPoint p)=0 :=
          (reebProjection_apply α R p v.2).symm.trans hw
        rw [h,zero_smul,sub_zero] at hW
        exact hv (Prod.ext hx hW)
      rw [hx,zero_pow (by decide : (2:ℕ)≠0),zero_add]
      exact sq_pos_of_ne_zero hc
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  · have hT : 0<T := hPos p w (reebProjection_in_contact_plane α R hR p v.2) hw
    have h : 0<v.1^2+c^2+T := add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) hT
    exact ⟨h.le,fun _=>h⟩

theorem native_hofer_61_cartesian_basis_columns_span
    (v : P) : v=v.1•domainS+v.2•domainT := by
  apply Prod.ext
  · change v.1=v.1*1+v.2*0
    ring
  · change v.2=v.1*0+v.2*1
    ring

theorem native_hofer_61_actual_lifted_gradient_pos_of_noncritical_projection
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E)
    (hPos : ∀ p w,Form.eval₁ α p w=0→w≠0→
       0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (u : P→M) (a : P→ℝ) (q : P) (hDu : mfderiv IP IE u q≠0) :
    0<nativeHofer61ActualLiftedGradient α R J u a q := by
  let L := mfderiv IP IE u q
  have hN : L domainS≠0 ∨ L domainT≠0 := by
    by_contra h
    push Not at h
    have hL : L=0 := by
      apply ContinuousLinearMap.ext
      intro v
      conv_lhs => rw [native_hofer_61_cartesian_basis_columns_span v]
      simp only [map_add,map_smul,h.1,h.2,smul_zero,add_zero,zero_apply]
    exact hDu hL
  have hNZ (v : P) (hv : L v≠0) : nativeHofer61ActualLiftedColumn (E:=E) u a q v≠(0:ℝ×E) := by
    intro h
    exact hv (congrArg (fun w : ℝ×E=>w.2) h)
  have hS := native_hofer_61_lifted_metric_sq_positive_on_actual_nonzero_fiber α R hR J hPos
    (u q) (nativeHofer61ActualLiftedColumn u a q domainS)
  have hT := native_hofer_61_lifted_metric_sq_positive_on_actual_nonzero_fiber α R hR J hPos
    (u q) (nativeHofer61ActualLiftedColumn u a q domainT)
  apply Real.sqrt_pos.2
  rcases hN with h|h
  · exact add_pos_of_pos_of_nonneg (hS.2 (hNZ _ h)) hT.1
  · exact add_pos_of_nonneg_of_pos hS.1 (hT.2 (hNZ _ h))

#print axioms native_hofer_61_lifted_metric_sq_rotated_columns
#print axioms native_hofer_61_lifted_metric_sq_positive_on_actual_nonzero_fiber
#print axioms native_hofer_61_actual_lifted_gradient_pos_of_noncritical_projection
end CannasHarness.Smooth.Ch11HoferNativeBubble
