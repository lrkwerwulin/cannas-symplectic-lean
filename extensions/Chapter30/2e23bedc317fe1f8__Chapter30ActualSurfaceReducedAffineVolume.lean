import CannasHarness.Chapter30ActualLiouvilleOrientedReweight
import CannasHarness.Chapter30ActualNativeOrientedCompactStokes

/-! For a genuine two-dimensional reduced manifold the normalized
power is exactly the original two-form (no missing factorial).
The exact correction term therefore disappears from the actual
signed Liouville integral. The conclusion concerns the actual
moving reduced measure, under the explicitly separate orientation
comparison that a subsequent true clock family must supply. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Module
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30NativeVolume
open Ch30ActualTopWedge

theorem actual_normalized_top_power_one_eq
    {V : Type*} [AddCommGroup V] [Module ℝ V] (A : V [⋀^Fin 2]→ₗ[ℝ]ℝ) :
    actualNormalizedTopExterior (actualPairedChartOrder 1) A=A := by
  classical
  let o := actualPairedChartOrder 1
  let A' := A.domDomCongr o.symm
  have he : rawPairedTensor (J:=Fin 1) (actualAlternatingTwoBilin A)=
      (A' : MultilinearMap ℝ (fun _ : Fin 1×Bool=>V) ℝ) := by
    ext x
    simp only [raw_paired_tensor_apply,Fin.prod_univ_one,actual_alternating_two_bilin_apply]
    change A ![x (0,false),x (0,true)]=A (x ∘ o.symm)
    congr 1
    funext i
    fin_cases i <;> rfl
  change (actualNormalizedPairedTopWedge (J:=Fin 1) (actualAlternatingTwoBilin A)).domDomCongr o=A
  rw [actual_normalized_paired_top_wedge_once,he,AlternatingMap.coe_alternatization]
  ext v
  simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,AlternatingMap.domDomCongr_apply,
    AlternatingMap.smul_apply]
  change (((2:ℝ)^1*(Nat.factorial 1:ℝ))⁻¹) * ((Nat.factorial (1*2):ℕ) • A ((v ∘ o) ∘ o.symm))=A v
  simp [Function.comp_def,nsmul_eq_mul]

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (RealCoordinates 2) M]
  [IsManifold 𝓘(ℝ,RealCoordinates 2) ∞ M]
local notation "E₂" => RealCoordinates 2
local notation "I₂" => 𝓘(ℝ,E₂)

theorem actual_symplectic_surface_normalized_top_form_eq (w : SymplecticForm E₂ M) :
    actualOriginalSmoothSymplecticVolume (n:=1) w=w.form := by
  funext x
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [actual_original_symplectic_volume_exact_intrinsic]
  exact actual_normalized_top_power_one_eq (w.form x).toAlternatingMap

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
variable [TopologicalSpace N] [ChartedSpace (RealCoordinates 2) N]
  [IsManifold 𝓘(ℝ,RealCoordinates 2) ∞ N] [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]

theorem actual_surface_reduced_volume_affine_of_exact_and_orientation
    (w : SymplecticForm E₂ M) (v : SymplecticForm E₂ N)
    (η : LiouvilleMeasure (n:=1) w) (ν : LiouvilleMeasure (n:=1) v) (e : M ≃ₘ⟮I₂,I₂⟯ N)
    (β : Form E₂ M 2) (hβ : β.IsSmooth) (t : ℝ)
    (α : Form E₂ M 1) (hα : α.IsSmooth)
    (hEx : Form.pullback e v.form=w.form-t • β+Form.exteriorDerivative α)
    (hOri : ∀ x,0≤actualOrientedTopRatio (n:=1) w (Form.pullback e v.form) x) :
    (ν.measure univ).toReal = actualOrientedTopIntegral (n:=1) w η (w.form-t • β) := by
  have hVol := actual_oriented_top_integral_eq_transported_liouville (n:=1) w v η ν e
    (by rw [actual_symplectic_surface_normalized_top_form_eq]; exact hOri)
  rw [actual_symplectic_surface_normalized_top_form_eq,hEx] at hVol
  have hInit : (w.form-t • β).IsSmooth := by
    intro p
    have hShape : Form.inChart (w.form-t • β) p =
        fun y=>Form.inChart w.form p y-t • Form.inChart β p y := by
      funext y
      ext z
      rfl
    rw [hShape]
    exact (w.isSymplectic.1 p).sub ((hβ p).const_smul t)
  change actualOrientedTopIntegral (n:=1) w η
    ((w.form-t • β)+actualFormDegreeCast (show 1+1=2*1 by rfl) (Form.exteriorDerivative α)) =
      (ν.measure univ).toReal at hVol
  exact hVol.symm.trans (actual_oriented_top_integral_exact_add (n:=1) (k:=1) rfl
    w η (w.form-t • β) hInit α hα)

section HalfDimension
variable {m : ℕ} {P Z : Type*}
  [TopologicalSpace P] [ChartedSpace (RealCoordinates (2*m)) P]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*m)) ∞ P]
  [TopologicalSpace Z] [ChartedSpace (RealCoordinates (2*m)) Z]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*m)) ∞ Z]
local notation "Eₛ" => RealCoordinates (2*m)

theorem actual_normalized_top_form_half_one_cast (hm : m=1) (hdegree : 2=2*m)
    (w : SymplecticForm Eₛ P) :
    actualOriginalSmoothSymplecticVolume w=actualFormDegreeCast hdegree w.form := by
  subst m
  exact actual_symplectic_surface_normalized_top_form_eq w

variable [MeasurableSpace P] [BorelSpace P] [CompactSpace P]

omit [CompactSpace P] [BorelSpace P] in
theorem actual_half_one_reference_volume (hm : m=1) (hdegree : 2=2*m)
    (w : SymplecticForm Eₛ P) (η : LiouvilleMeasure w) :
    actualOrientedTopIntegral w η (actualFormDegreeCast hdegree w.form) =
      (η.measure univ).toReal := by
  rw [←actual_normalized_top_form_half_one_cast hm hdegree]
  exact actual_oriented_top_integral_reference w η

theorem actual_half_one_affine_oriented_integral (hm : m=1) (hdegree : 2=2*m)
    (w : SymplecticForm Eₛ P) (η : LiouvilleMeasure w)
    (β : Form Eₛ P 2) (hβ : β.IsSmooth) (t : ℝ) :
    actualOrientedTopIntegral w η (actualFormDegreeCast hdegree (w.form-t • β)) =
      (η.measure univ).toReal - t * actualOrientedTopIntegral w η (actualFormDegreeCast hdegree β) := by
  subst m
  let nrm := actualOrientedTopRatio (n:=1) w
  have hLinear (x : P) : nrm (w.form-t • β) x=nrm w.form x-t*nrm β x := by
    change (w.form x (actualLiouvilleOrderedBasis 1) - t * β x (actualLiouvilleOrderedBasis 1)) /
      actualOriginalSmoothSymplecticVolume (n:=1) w x (actualLiouvilleOrderedBasis 1) = _
    simp only [sub_div,nrm,actualOrientedTopRatio,mul_div_assoc]
  have hi := actual_oriented_top_integrable (n:=1) w η β hβ
  have hw := actual_oriented_top_integrable (n:=1) w η w.form w.isSymplectic.1
  change (∫ x,nrm (w.form-t • β) x ∂η.measure)=_
  rw [funext hLinear,integral_sub hw (hi.const_mul t),integral_const_mul]
  change actualOrientedTopIntegral (n:=1) w η w.form -
    t * actualOrientedTopIntegral (n:=1) w η β=_
  rw [←actual_symplectic_surface_normalized_top_form_eq w,actual_oriented_top_integral_reference]
  rfl

variable [T2Space P] [MeasurableSpace Z] [BorelSpace Z] [LindelofSpace Z]

theorem actual_half_one_volume_affine_of_exact_and_orientation
    (hm : m=1) (hdegree : 2=2*m)
    (w : SymplecticForm Eₛ P) (v : SymplecticForm Eₛ Z)
    (η : LiouvilleMeasure w) (ν : LiouvilleMeasure v)
    (e : P ≃ₘ⟮𝓘(ℝ,Eₛ),𝓘(ℝ,Eₛ)⟯ Z)
    (β : Form Eₛ P 2) (hβ : β.IsSmooth) (t : ℝ)
    (α : Form Eₛ P 1) (hα : α.IsSmooth)
    (hEx : Form.pullback e v.form=w.form-t • β+Form.exteriorDerivative α)
    (hOri : ∀ x,0≤actualOrientedTopRatio w (Form.pullback e (actualOriginalSmoothSymplecticVolume v)) x) :
    (ν.measure univ).toReal = actualOrientedTopIntegral w η (actualFormDegreeCast hdegree (w.form-t • β)) := by
  subst m
  rw [actual_symplectic_surface_normalized_top_form_eq] at hOri
  exact actual_surface_reduced_volume_affine_of_exact_and_orientation w v η ν e β hβ t α hα hEx hOri
end HalfDimension

#print axioms actual_normalized_top_power_one_eq
#print axioms actual_symplectic_surface_normalized_top_form_eq
#print axioms actual_surface_reduced_volume_affine_of_exact_and_orientation
#print axioms actual_normalized_top_form_half_one_cast
#print axioms actual_half_one_affine_oriented_integral
#print axioms actual_half_one_volume_affine_of_exact_and_orientation
end CannasHarness.Smooth.Ch30NativeVolume
