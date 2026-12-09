import CannasHarness.CodexAIGCChapter25CircleParameterEquivalence

/-! §25.5, PDF168:b011–012: the global angular-form version of the
circle gauge shift, also valid without a global real angle lift. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine Ch25GaugeAction Ch27CP1Moment Ch26TorusTranslation

local notation "C" => EuclideanSpace ℝ (Fin 1)
local notation "J" => 𝓡 1
local notation "R" => 𝓘(ℝ,ℝ)

def globalCircleAngularCovector (z : Circle) : C →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := C)
    (F := ℝ) (0 : Fin 1)).symm (angleForm z)

private def ambientCircleD (z : Circle) : C →L[ℝ] ℂ :=
  mfderiv J 𝓘(ℝ,ℂ) (fun q : Circle => (q : ℂ)) z

private theorem globalCircleAmbient_smooth :
    ContMDiff J 𝓘(ℝ,ℂ) ∞ (fun z : Circle => (z : ℂ)) := by
  letI ch25GlobalCircleAmbientDimension : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  exact contMDiff_coe_sphere

theorem globalCircleAngularCovector_eval (z : Circle) (v : C) :
    globalCircleAngularCovector z v = (star (z : ℂ) * ambientCircleD z v).im := rfl

theorem globalCircleAngularCovector_eq_leftTranslate (z : Circle) (v : C) :
    globalCircleAngularCovector z v =
      unitAngularCovector ((mfderiv J J (fun q : Circle => z⁻¹ * q) z : C →L[ℝ] C) v) := by
  let f : Circle → Circle := fun q => z⁻¹ * q
  let ι : Circle → ℂ := fun q => (q : ℂ)
  let L : ℂ →L[ℝ] ℂ :=
    (((star (z : ℂ)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
  have he : ι ∘ f = L ∘ ι := by
    funext q
    change ((z⁻¹ * q : Circle) : ℂ) = star (z : ℂ) * (q : ℂ)
    rw [Circle.coe_mul,Circle.coe_inv_eq_conj]
    rfl
  have hι : ContMDiff J 𝓘(ℝ,ℂ) ∞ ι := globalCircleAmbient_smooth
  let df : C →L[ℝ] C := mfderiv J J f z
  have hf : ContMDiff J J ∞ f := contMDiff_mul_left
  have hc : (show C →L[ℝ] ℂ from mfderiv J 𝓘(ℝ,ℂ) (ι ∘ f) z) =
      (ambientCircleD (f z)).comp df :=
    mfderiv_comp z (hι.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have hd : (show C →L[ℝ] ℂ from mfderiv J 𝓘(ℝ,ℂ) (L ∘ ι) z) =
      L.comp (ambientCircleD z) := by
    rw [mfderiv_comp z L.differentiableAt.mdifferentiableAt (hι.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv,L.fderiv]
    rfl
  have hfz : f z = 1 := inv_mul_cancel z
  rw [he,hd,hfz] at hc
  have hv : L (ambientCircleD z v) = ambientCircleD 1 (df v) := DFunLike.congr_fun hc v
  change globalCircleAngularCovector z v = globalCircleAngularCovector 1 (df v)
  rw [globalCircleAngularCovector_eval,globalCircleAngularCovector_eval]
  change (L (ambientCircleD z v)).im = _
  rw [hv,Circle.coe_one,star_one,one_mul]

theorem globalCircleAngularCovector_inv (z : Circle) (v : C) :
    globalCircleAngularCovector z⁻¹ ((mfderiv J J (fun q : Circle => q⁻¹) z : C →L[ℝ] C) v) =
      -globalCircleAngularCovector z v := by
  let ι : Circle → ℂ := fun q => (q : ℂ)
  let f : Circle → Circle := fun q => q⁻¹
  let df : C →L[ℝ] C := mfderiv J J f z
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hι : ContMDiff J 𝓘(ℝ,ℂ) ∞ ι := globalCircleAmbient_smooth
  have he : ι ∘ f = L ∘ ι := funext Circle.coe_inv_eq_conj
  have hc : (show C →L[ℝ] ℂ from mfderiv J 𝓘(ℝ,ℂ) (ι ∘ f) z) =
      (ambientCircleD (f z)).comp df :=
    mfderiv_comp z (hι.mdifferentiableAt (by simp))
      ((contMDiff_inv (I := J) (n := ∞)).mdifferentiableAt (by simp))
  have hd : (show C →L[ℝ] ℂ from mfderiv J 𝓘(ℝ,ℂ) (L ∘ ι) z) =
      L.comp (ambientCircleD z) := by
    rw [mfderiv_comp z L.differentiableAt.mdifferentiableAt (hι.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv,L.fderiv]
    rfl
  rw [he,hd] at hc
  have hv : L (ambientCircleD z v) = ambientCircleD z⁻¹ (df v) := DFunLike.congr_fun hc v
  rw [globalCircleAngularCovector_eval,globalCircleAngularCovector_eval]
  change (star ((z⁻¹ : Circle) : ℂ) * ambientCircleD z⁻¹ (df v)).im = _
  rw [← hv,Circle.coe_inv_eq_conj]
  change (star (star (z : ℂ)) * star (ambientCircleD z v)).im =
    -((star (z : ℂ)) * ambientCircleD z v).im
  rw [← star_mul, mul_comm (ambientCircleD z v)]
  exact Complex.conj_im _

#print axioms globalCircleAngularCovector_eq_leftTranslate
#print axioms globalCircleAngularCovector_inv

variable {E M F B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B] [ChartedSpace F B]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem circleMapActor_scalarConnection_eval
    (ψ : SmoothAction C Circle E M) (A : ConnectionForms ψ)
    (s : M → Circle) (hs : ContMDiff 𝓘(ℝ,E) J ∞ s) (p : M) (v : E) :
    let f := fun q => ψ.action (s q) q
    let df : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f p
    let ds : E →L[ℝ] C := mfderiv 𝓘(ℝ,E) J s p
    unitAngularCovector (A.1 (f p) (df v)) =
      unitAngularCovector (A.1 p v) + globalCircleAngularCovector (s p) (ds v) := by
  let g := s p
  let L : Circle → Circle := fun z => g⁻¹ * z
  let τ := L ∘ s
  let H : Circle × M → M := fun z => ψ.action z.1 z.2
  let j : M → Circle × M := fun q => (τ q,q)
  let k := H ∘ j
  let f : M → M := fun q => ψ.action (s q) q
  have hL : ContMDiff J J ∞ L := contMDiff_mul_left
  have hτ : ContMDiff 𝓘(ℝ,E) J ∞ τ := hL.comp hs
  have hj : ContMDiff 𝓘(ℝ,E) ((J).prod 𝓘(ℝ,E)) ∞ j := hτ.prodMk contMDiff_id
  have hk : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ k := ψ.smooth.comp hj
  have hτ0 : τ p = 1 := inv_mul_cancel g
  have hj0 : j p = (1,p) := by change (τ p,p) = _; rw [hτ0]
  have hkp : k p = p := by change ψ.action (τ p) p = p; rw [hτ0,ψ.one]
  have heq : f = ψ.action g ∘ k := by
    funext q
    change ψ.action (s q) q = ψ.action g (ψ.action (g⁻¹ * s q) q)
    rw [← ψ.mul,← mul_assoc,mul_inv_cancel,one_mul]
  let dL : C →L[ℝ] C := mfderiv J J L (s p)
  let ds : E →L[ℝ] C := mfderiv 𝓘(ℝ,E) J s p
  let dτ : E →L[ℝ] C := mfderiv 𝓘(ℝ,E) J τ p
  let dj : E →L[ℝ] C × E := mfderiv 𝓘(ℝ,E) ((J).prod 𝓘(ℝ,E)) j p
  let dk : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) k p
  let df : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f p
  let dg (q : M) : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) q
  let dH (z : Circle × M) : C × E →L[ℝ] E := mfderiv ((J).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) H z
  have hDτ : dτ = dL.comp ds := mfderiv_comp p (hL.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  have hDj : dj v = (dτ v,v) := by
    let di : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (id : M → M) p
    have hh : dj = dτ.prod di := mfderiv_prodMk (hτ.mdifferentiableAt (by simp)) mdifferentiableAt_id
    rw [hh,show di = ContinuousLinearMap.id ℝ E from mfderiv_id]
    rfl
  have hDk : dk = (dH (j p)).comp dj :=
    mfderiv_comp p (ψ.smooth.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
  have hDf : df = (dg p).comp dk := by
    have hh : (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g ∘ k) p) =
        (dg (k p)).comp dk :=
      mfderiv_comp p ((action_map_contMDiff ψ g).mdifferentiableAt (by simp))
        (hk.mdifferentiableAt (by simp))
    rw [← heq,hkp] at hh
    exact hh
  let u : E := ψ.fundamental (dτ v) p
  have hDr : dH (1,p) (dτ v,v) = u + v := by
    let d₁ : C →L[ℝ] E := mfderiv J 𝓘(ℝ,E) (fun z : Circle => H (z,p)) 1
    let d₂ : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun q : M => H (1,q)) p
    have h : dH (1,p) (dτ v,v) = d₁ (dτ v) + d₂ v :=
      mfderiv_prod_eq_add_apply (ψ.smooth.mdifferentiableAt (by simp))
    have h₂ : (fun q : M => H (1,q)) = id := funext ψ.one
    have he : d₂ = ContinuousLinearMap.id ℝ E := by
      change (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun q : M => H (1,q)) p) = _
      rw [h₂,mfderiv_id]
      rfl
    rw [h,he,ContinuousLinearMap.id_apply]
    rfl
  have hK : dk v = u + v := by rw [hDk, ContinuousLinearMap.comp_apply,hDj,hj0,hDr]
  change unitAngularCovector (A.1 (f p) (df v)) = _
  rw [show f p = ψ.action g p from rfl,hDf,ContinuousLinearMap.comp_apply]
  have hA : A.1 (ψ.action g p) (dg p (dk v)) = A.1 p (dk v) := by
    have hh := A.2.equivariant g p (dk v)
    change _ = adjointCLM (D := C) g (A.1 p (dk v)) at hh
    rw [connectionAdjointCLM_eq_id_of_comm,ContinuousLinearMap.id_apply] at hh
    exact hh
  rw [hA,hK]
  let ap : E →L[ℝ] C := A.1 p
  change unitAngularCovector (ap (u + v)) =
    unitAngularCovector (ap v) + globalCircleAngularCovector (s p) (ds v)
  rw [map_add, map_add, show ap u = dτ v from A.2.vertical _ p, add_comm,
    hDτ, ContinuousLinearMap.comp_apply]
  congr 1
  exact (globalCircleAngularCovector_eq_leftTranslate (s p) (ds v)).symm

#print axioms circleMapActor_scalarConnection_eval

local notation "CircleMaps" => C^∞⟮𝓘(ℝ,F), B; J, Circle⟯

def circleGaugeAngularShift (h : CircleMaps) : Form F B 1 :=
  Form.pullback (E := F) (h : B → Circle) angleForm

/-- Literal shift at each actual tangent of any smooth gauge h, with
global angular form η and no assumed real lift of h. -/
theorem circleGaugeMap_scalar_connection_shift
    (ψ : SmoothAction C Circle E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π) (h : CircleMaps)
    (A : ConnectionForms ψ) (p : M) (v : E) :
    let dπ : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p
    unitAngularCovector (((gaugeFromSmoothMap hπ h • A).1 p) v) =
      unitAngularCovector (A.1 p v) - Form.eval₁ (circleGaugeAngularShift h) (π p) (dπ v) := by
  let dπ : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p
  let s : M → Circle := (h : B → Circle) ∘ π
  let inv : Circle → Circle := fun z => z⁻¹
  let f : M → M := fun q => ψ.action (inv (s q)) q
  let g := gaugeFromSmoothMap hπ h
  have hs : ContMDiff 𝓘(ℝ,E) J ∞ s := h.contMDiff.comp hπ.projection_smooth
  have hi : ContMDiff J J ∞ inv := contMDiff_inv J ∞
  have hinv : (g.1.symm : M → M) = f := rfl
  let d (k : M → M) : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) k p
  change unitAngularCovector (A.1 (g.1.symm p) (d g.1.symm v)) = _
  rw [hinv]
  have hA := circleMapActor_scalarConnection_eval ψ A (inv ∘ s) (hi.comp hs) p v
  let di : C →L[ℝ] C := mfderiv J J inv (s p)
  let ds : E →L[ℝ] C := mfderiv 𝓘(ℝ,E) J s p
  let dh : F →L[ℝ] C := mfderiv 𝓘(ℝ,F) J h (π p)
  let dt : E →L[ℝ] C := mfderiv 𝓘(ℝ,E) J (inv ∘ s) p
  change unitAngularCovector (A.1 (f p) (d f v)) =
    unitAngularCovector (A.1 p v) + globalCircleAngularCovector (s p)⁻¹ (dt v) at hA
  rw [hA]
  have hdt : dt = di.comp ds :=
    mfderiv_comp p (hi.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  have hds : ds = dh.comp dπ :=
    mfderiv_comp p (h.contMDiff.mdifferentiableAt (by simp)) (hπ.projection_smooth.mdifferentiableAt (by simp))
  have hInv : globalCircleAngularCovector (s p)⁻¹ (di (ds v)) =
      -globalCircleAngularCovector (s p) (ds v) :=
    globalCircleAngularCovector_inv (s p) (ds v)
  rw [hdt,ContinuousLinearMap.comp_apply,hInv,hds,ContinuousLinearMap.comp_apply,sub_eq_add_neg]
  rfl

theorem circleGaugeAngularShift_exp
    (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,F) R ∞ θ) :
    circleGaugeAngularShift (⟨Circle.exp ∘ θ,contMDiff_circleExp.comp hθ⟩ : CircleMaps) =
      ch25Differential θ := by
  funext p
  ext w
  let v : F := w 0
  let dθ : F →L[ℝ] ℝ := mfderiv 𝓘(ℝ,F) R θ p
  let DE : ℝ →L[ℝ] C := mfderiv R J Circle.exp (θ p)
  let DH : F →L[ℝ] C := mfderiv 𝓘(ℝ,F) J (Circle.exp ∘ θ) p
  change globalCircleAngularCovector (Circle.exp (θ p)) (DH v) = dθ v
  have hD : DH = DE.comp dθ :=
    mfderiv_comp p ((contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp))
      (hθ.mdifferentiableAt (by simp))
  have hv : DE (dθ v) = (dθ v) • DE 1 := by
    have hh := DE.map_smul (dθ v) (1 : ℝ)
    rw [smul_eq_mul,mul_one] at hh
    exact hh
  have h₁ : globalCircleAngularCovector (Circle.exp (θ p)) (DE 1) = 1 :=
    angleForm_exp_velocity (θ p)
  rw [hD,ContinuousLinearMap.comp_apply,hv,map_smul,h₁,smul_eq_mul,mul_one]

#print axioms circleGaugeMap_scalar_connection_shift
#print axioms circleGaugeAngularShift_exp

/-- The actual angular form has vanishing chart derivatives as a
consequence of the one-dimensional native circle model. -/
theorem nativeCircleAngleForm_isClosed : angleForm.IsClosed := by
  intro p y _
  let A := extDerivWithin (Form.inChart angleForm p) (chartAt C p).target y
  let b := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  let zero : C [⋀^Fin 2]→L[ℝ] ℝ := 0
  have he := Module.Basis.ext_multilinear (f := A.toAlternatingMap.toMultilinearMap)
    (g := zero.toAlternatingMap.toMultilinearMap) (fun _ => b) (by
      intro w
      change A (fun i : Fin 2 => b (w i)) = 0
      exact A.map_eq_zero_of_eq _ (congrArg b (Subsingleton.elim (w (0 : Fin 2)) (w 1)))
        (by decide : (0 : Fin 2) ≠ 1))
  ext v
  exact DFunLike.congr_fun he v

#print axioms nativeCircleAngleForm_isClosed
end CannasHarness.Smooth.Ch25Curvature
