import CannasHarness.Chapter11HoferNative61ActualMobiusGroupNormalForm

/-! Independent literal alpha-free holomorphic fractional inputs
on the open unit disk and a unique standard pair on the original
Cartesian closed disk. There is no hypothesis of circle preservation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open Set Complex Function
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch11HoferNativeBubble
private abbrev RawP := ℝ×ℝ
private abbrev rawO : Set ℂ := {z | ‖z‖<1}
private abbrev rawK : Set ℂ := {z | ‖z‖≤1}
local notation "CE" => Complex.equivRealProdCLM

theorem rawHoferEq61EveryActualOpenDiskHolomorphicFractionHasUniqueCartesianParameters
    (a b c e : ℂ) (hdet : a*e-b*c≠0)
    (hN : ∀ z : ℂ,‖z‖<1→c*z+e≠0)
    (hMap : ∀ z : ℂ,‖z‖<1→‖(a*z+b)/(c*z+e)‖<1)
    (hSurj : ∀ q : ℂ,‖q‖<1→∃ z : ℂ,‖z‖<1 ∧ (a*z+b)/(c*z+e)=q) :
    (∀ z : ℂ,‖z‖≤1→c*z+e≠0) ∧
    let Good := fun (t : Prod ℂ ℂ) => ‖t.1‖<1 ∧ ‖t.2‖=1 ∧
      ∀ v : RawP,v.1^2+v.2^2≤(1:ℝ)^2→
        CE ((a*Complex.equivRealProdCLM.symm v+b)/(c*Complex.equivRealProdCLM.symm v+e))=
        CE (t.2*((Complex.equivRealProdCLM.symm v-t.1)/(1-star t.1*Complex.equivRealProdCLM.symm v)))
    ∃ t,Good t ∧ ∀ s,Good s→s=t := by
  have hMaps : MapsTo (nativeHofer61ComplexFraction a b c e) rawO rawO :=
    fun z hz=>hMap z hz
  have hS : SurjOn (nativeHofer61ComplexFraction a b c e) rawO rawO :=
    fun z hz=>hSurj z hz
  refine ⟨fun z hz=>(native_hofer_61_actual_fraction_no_closed_pole_of_open_disk_map hdet hN hMaps z hz).1,?_⟩
  exact native_hofer_61_true_fraction_automorphism_classified_on_original_cartesian_disk hdet hN hMaps hS

theorem rawHoferEq61StandardActualFractionIsHolomorphicAndOntoTheOpenDisk
    (center phase : ℂ) (hb : ‖center‖<1) (hp : ‖phase‖=1) :
    let F : ℂ→ℂ := fun z=>phase*((z-center)/(1-star center*z))
    MapsTo F rawO rawO ∧ SurjOn F rawO rawO ∧
      ∀ z∈rawK,HasDerivAt F (phase*(((1-‖center‖^2:ℝ):ℂ)/(1-star center*z)^2)) z := by
  obtain ⟨_,_,hO,hS,hF,hD⟩ := native_hofer_61_true_standard_parameter_is_genuine_holomorphic_fraction hb hp
  rw [hF] at hO hS hD
  exact ⟨hO,hS,hD⟩

#print axioms rawHoferEq61EveryActualOpenDiskHolomorphicFractionHasUniqueCartesianParameters
#print axioms rawHoferEq61StandardActualFractionIsHolomorphicAndOntoTheOpenDisk
