import CannasHarness.Chapter28ActualOriginalCharacterFrameTransport

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11800000
noncomputable section
open Function Module Set
open LinearMap (BilinForm)
namespace CannasHarness.RawActualOriginalSliceChoiceComparison
open CannasHarness.Chapter28ActualTransverseSliceQuotientEquiv
open CannasHarness.Chapter28ActualSymplecticSliceChoiceInvariant

local notation "V" => (ℝ×(ℝ×ℝ))
def rawQ : V→ₗ[ℝ]ℝ := LinearMap.fst ℝ ℝ (ℝ×ℝ)
def rawX : V→ₗ[ℝ]ℝ := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ×ℝ))
def rawY : V→ₗ[ℝ]ℝ := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ×ℝ))

/-- Actual rank-two alternating form and two different actual
complements to its orbit axis. -/
def rawPair : BilinForm ℝ V := rawX.smulRight rawY-rawY.smulRight rawX
def rawOrbit : Submodule ℝ V := rawX.ker⊓rawY.ker
def rawZeroSlice : Submodule ℝ V := rawQ.ker
def rawSlopeSlice : Submodule ℝ V := (rawQ-rawX).ker
def rawOrthogonal : Submodule ℝ V := rawPair.orthogonal rawOrbit

theorem rawPair_alt : rawPair.IsAlt := by
  intro u
  change u.2.1*u.2.2-u.2.2*u.2.1=0
  ring

theorem rawOrthogonal_top : rawOrthogonal=⊤ := by
  apply top_unique
  intro v _
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  intro u hu
  have hx : u.2.1=0 := hu.1
  have hy : u.2.2=0 := hu.2
  change u.2.1*v.2.2-u.2.2*v.2.1=0
  rw [hx,hy]
  ring

theorem rawZeroSlice_complement :
    rawOrbit⊔rawZeroSlice=rawOrthogonal := by
  rw [rawOrthogonal_top]
  apply top_unique
  intro v _
  exact Submodule.mem_sup.mpr
    ⟨(v.1,0,0),⟨rfl,rfl⟩,(0,v.2),rfl,by ext <;> simp⟩

theorem rawSlopeSlice_complement :
    rawOrbit⊔rawSlopeSlice=rawOrthogonal := by
  rw [rawOrthogonal_top]
  apply top_unique
  intro v _
  refine Submodule.mem_sup.mpr ⟨(v.1-v.2.1,0,0),⟨rfl,rfl⟩,(v.2.1,v.2),?_,?_⟩
  · change v.2.1-v.2.1=0
    exact sub_self _
  · ext <;> simp

theorem rawZeroSlice_disjoint : Disjoint rawOrbit rawZeroSlice := by
  apply disjoint_iff_inf_le.mpr
  intro u hu
  have hq : u.1=0 := hu.2
  have hx : u.2.1=0 := hu.1.1
  have hy : u.2.2=0 := hu.1.2
  rw [Submodule.mem_bot]
  exact Prod.ext hq (Prod.ext hx hy)

theorem rawSlopeSlice_disjoint : Disjoint rawOrbit rawSlopeSlice := by
  apply disjoint_iff_inf_le.mpr
  intro u hu
  have hq : u.1-u.2.1=0 := hu.2
  have hx : u.2.1=0 := hu.1.1
  have hy : u.2.2=0 := hu.1.2
  rw [hx,sub_zero] at hq
  rw [Submodule.mem_bot]
  exact Prod.ext hq (Prod.ext hx hy)

def rawZeroVec (x y : ℝ) : rawZeroSlice := ⟨(0,x,y),rfl⟩
def rawSlopeVec (x y : ℝ) : rawSlopeSlice := ⟨(x,x,y),sub_self x⟩

local notation "C" => actualSameOrbitTransverseSliceEquiv rawOrbit rawOrthogonal rawZeroSlice
  rawZeroSlice_complement rawSlopeSlice_complement rawZeroSlice_disjoint rawSlopeSlice_disjoint

theorem rawActualSlopingComplement_forward (x y : ℝ) : C (rawZeroVec x y)=rawSlopeVec x y := by
  symm
  apply actualSameOrbitTransverseSliceEquiv_unique
  change (x, x, y)-(0, x, y)∈rawOrbit
  exact ⟨sub_self x,sub_self y⟩

theorem rawActualSlopingComplement_inverse (x y : ℝ) : (C).symm (rawSlopeVec x y)=rawZeroVec x y := by
  rw [←rawActualSlopingComplement_forward x y,ContinuousLinearEquiv.symm_apply_apply]

theorem rawActualSlopingComplement_not_ambient_identity :
    (C (rawZeroVec 1 0)).val≠(rawZeroVec 1 0).val := by
  rw [rawActualSlopingComplement_forward]
  intro he
  have h : (1:ℝ)=0 := congrArg Prod.fst he
  norm_num at h

theorem rawActualSlopingComplement_signed_area :
    rawPair (C (rawZeroVec 1 0)).val (C (rawZeroVec 0 1)).val=1 := by
  rw [actualSameOrbitTransverseSliceEquiv_preserves_form rawOrbit rawOrthogonal rawZeroSlice rawSlopeSlice
    rawZeroSlice_complement rawSlopeSlice_complement rawZeroSlice_disjoint rawSlopeSlice_disjoint rawPair rawPair_alt rfl]
  change (1:ℝ)*1-0*0=1
  norm_num

end CannasHarness.RawActualOriginalSliceChoiceComparison

#print axioms CannasHarness.Chapter28ActualTransverseSliceQuotientEquiv.actualOrbitQuotientSubmodule
#print axioms CannasHarness.Chapter28ActualTransverseSliceQuotientEquiv.actualTransverseSliceQuotientMap
#print axioms CannasHarness.Chapter28ActualTransverseSliceQuotientEquiv.actualTransverseSliceQuotientMap_bijective
#print axioms CannasHarness.Chapter28ActualTransverseSliceQuotientEquiv.actualTransverseSliceQuotientEquiv
#print axioms CannasHarness.Chapter28ActualTransverseSliceQuotientEquiv.actualTransverseSliceQuotientEquiv_apply
#print axioms CannasHarness.Chapter28ActualTransverseSliceQuotientEquiv.actualSameOrbitTransverseSliceEquiv
#print axioms CannasHarness.Chapter28ActualTransverseSliceQuotientEquiv.actualSameOrbitTransverseSliceEquiv_sameQuotient
#print axioms CannasHarness.Chapter28ActualTransverseSliceQuotientEquiv.actualSameOrbitTransverseSliceEquiv_diff_mem
#print axioms CannasHarness.Chapter28ActualTransverseSliceQuotientEquiv.actualSameOrbitTransverseSliceEquiv_unique
#print axioms CannasHarness.Chapter28ActualSymplecticSliceChoiceInvariant.actualSameOrbitTransverseSliceEquiv_intertwines
#print axioms CannasHarness.Chapter28ActualSymplecticSliceChoiceInvariant.actualSameOrbitTransverseSliceEquiv_preserves_form
#print axioms CannasHarness.Chapter28ActualOriginalCharacterFrameTransport.actualTransportedOriginalCharacterFrame
#print axioms CannasHarness.Chapter28ActualOriginalCharacterFrameTransport.actualTransportedOriginalCharacterFrame_apply
#print axioms CannasHarness.Chapter28ActualOriginalCharacterFrameTransport.actualTransportedOriginalCharacterFrame_form
#print axioms CannasHarness.Chapter28ActualOriginalCharacterFrameTransport.actualTransportedOriginalCharacterFrame_action
#print axioms CannasHarness.RawActualOriginalSliceChoiceComparison.rawActualSlopingComplement_forward
#print axioms CannasHarness.RawActualOriginalSliceChoiceComparison.rawActualSlopingComplement_inverse
#print axioms CannasHarness.RawActualOriginalSliceChoiceComparison.rawActualSlopingComplement_not_ambient_identity
#print axioms CannasHarness.RawActualOriginalSliceChoiceComparison.rawActualSlopingComplement_signed_area
