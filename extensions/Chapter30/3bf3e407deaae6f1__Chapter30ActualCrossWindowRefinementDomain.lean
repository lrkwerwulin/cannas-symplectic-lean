import CannasHarness.Chapter30ActualFiniteIsotropyNeighborhood
import CannasHarness.Chapter30ActualCrossWindowInvariantQuotient

/-! An invariant subchart inside an open lift has an actual open
image in the original slice. Promote it to a true smaller
stabilizer neighborhood only using the old separation and the
entire actual point stabilizer, not an effective surrogate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Topology TopologicalSpace
namespace CannasHarness.Smooth.Ch30ActualCoarseBetaAgreement
open Ch30ActualLiteralSliceIsotropy Ch30ActualCrossWindow

def actualCrossWindowOpenSubchart {L : Type*} [TopologicalSpace L]
    (P : Opens L) (R : Opens P) : Opens L :=
  ⟨(Subtype.val : P→L) '' (R:Set P),P.isOpen.isOpenMap_subtype_val _ R.isOpen⟩

theorem actual_cross_window_open_subchart_mono {L : Type*} [TopologicalSpace L]
    (P : Opens L) (R : Opens P) (N : Set L) (hN : (P:Set L)⊆N) :
    (actualCrossWindowOpenSubchart P R:Set L)⊆N := by
  rintro z ⟨x,_,rfl⟩
  exact hN x.property

section Stabilizer
variable {K A L : Type*} [Group K] [Group A] [MulAction A L] [TopologicalSpace L]

/-- Restrict the genuine group injection to an isomorphism onto
the original point stabilizer; no quotient of either group. -/
def actualMatchedPointStabilizerEquiv (x : L) (ι : K→*A) (hi : Injective ι)
    (hK : ∀ a : A,a∈MulAction.stabilizer A x ↔ ∃ k : K,ι k=a) :
    K≃*MulAction.stabilizer A x :=
  MulEquiv.ofBijective (ι.codRestrict _ (fun k=>(hK (ι k)).mpr ⟨k,rfl⟩))
    ⟨fun k l e=>hi (congrArg Subtype.val e),fun a=>by
      obtain ⟨k,hk⟩ := (hK a.val).mp a.property
      exact ⟨k,Subtype.ext hk⟩⟩

def actualCrossWindowLiftedIsotropyNeighborhood
    (P : Opens L) [MulAction K P] (x : P) (R : Opens P) (hx : x∈R)
    (N : ActualFiniteIsotropyNeighborhood A x.val) (hN : (P:Set L)⊆N.carrier)
    (ι : K→*A) (hι : ∀ (k : K) (z : P),(k•z).val=(ι k)•z.val)
    (hK : ∀ a : A,a∈MulAction.stabilizer A x.val ↔ ∃ k : K,ι k=a)
    (hR : ∀ (k : K) (z : P),k•z∈R ↔ z∈R) :
    ActualFiniteIsotropyNeighborhood A x.val := by
  let U := actualCrossWindowOpenSubchart P R
  have hU : (U:Set L)⊆N.carrier := actual_cross_window_open_subchart_mono P R N.carrier hN
  have hAct (a : MulAction.stabilizer A x.val) (z : L) (hz : z∈U) : a.val•z∈U := by
    obtain ⟨k,hk⟩ := (hK a.val).mp a.property
    obtain ⟨y,hy,rfl⟩ := hz
    exact ⟨k•y,(hR k y).mpr hy,(hι k y).trans (congrArg (fun b : A=>b•y.val) hk)⟩
  refine ⟨U,⟨x,hx,rfl⟩,fun a z=>⟨fun h=>?_,hAct a z⟩,fun a ha=>?_⟩
  · have h' := hAct a⁻¹ (a.val•z) h
    simpa only [Subgroup.coe_inv,inv_smul_smul] using h'
  · exact (N.disjoint_translate a ha).mono (image_mono hU) hU

@[simp] theorem actual_cross_window_lifted_isotropy_carrier
    (P : Opens L) [MulAction K P] (x : P) (R : Opens P) (hx : x∈R)
    (N : ActualFiniteIsotropyNeighborhood A x.val) (hN : (P:Set L)⊆N.carrier)
    (ι : K→*A) (hι : ∀ (k : K) (z : P),(k•z).val=(ι k)•z.val)
    (hK : ∀ a : A,a∈MulAction.stabilizer A x.val ↔ ∃ k : K,ι k=a)
    (hR : ∀ (k : K) (z : P),k•z∈R ↔ z∈R) :
    (actualCrossWindowLiftedIsotropyNeighborhood P x R hx N hN ι hι hK hR).carrier=
      actualCrossWindowOpenSubchart P R := rfl
end Stabilizer

section Paired
variable {K L₁ L₂ Z₁ Z₂ : Type*} [Group K] [Finite K]
  [TopologicalSpace L₁] [TopologicalSpace L₂] [MulAction K L₁] [MulAction K L₂]

/-- Shrink both versions of a genuine equivariant local lift
into arbitrary requested coordinate opens, keeping an exact
forward image rather than taking two unrelated shrinks. -/
theorem exists_actual_paired_invariant_image_shrink
    (f : L₁≃ₜL₂) (he : ∀ (k : K) (z : L₁),f (k•z)=k•f z)
    (x : L₁) (hx : ∀ k : K,k•x=x)
    (hs : ∀ k : K,Continuous (fun z : L₁=>k•z))
    (A : Opens L₁) (B : Opens L₂) (hA : x∈A) (hB : f x∈B) :
    ∃ (R₁ : Opens L₁) (R₂ : Opens L₂),
      x∈R₁ ∧ f x∈R₂ ∧ (R₁:Set L₁)⊆A ∧ (R₂:Set L₂)⊆B ∧
      (∀ (k : K) (z : L₁),k•z∈R₁ ↔ z∈R₁) ∧
      (∀ (k : K) (z : L₂),k•z∈R₂ ↔ z∈R₂) ∧
      (R₂:Set L₂)=f '' (R₁:Set L₁) := by
  let C : Opens L₁ := ⟨(A:Set L₁)∩f⁻¹'(B:Set L₂),A.isOpen.inter (B.isOpen.preimage f.continuous)⟩
  obtain ⟨R₁,h1,hSub,hInv⟩ := exists_actual_finite_fixed_open_shrink x hx hs C ⟨hA,hB⟩
  let R₂ : Opens L₂ := ⟨f '' (R₁:Set L₁),f.isOpenMap _ R₁.isOpen⟩
  have hAct (k : K) (z : L₂) (hz : z∈R₂) : k•z∈R₂ := by
    obtain ⟨y,hy,rfl⟩ := hz
    exact ⟨k•y,(hInv k y).mpr hy,he k y⟩
  have hInv₂ (k : K) (z : L₂) : k•z∈R₂ ↔ z∈R₂ :=
    ⟨fun h=>by simpa only [inv_smul_smul] using hAct k⁻¹ (k•z) h,hAct k z⟩
  refine ⟨R₁,R₂,h1,⟨x,h1,rfl⟩,fun _ hz=>(hSub hz).1,?_,hInv,hInv₂,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (hSub hz).2
end Paired

#print axioms actual_cross_window_open_subchart_mono
#print axioms actualMatchedPointStabilizerEquiv
#print axioms actualCrossWindowLiftedIsotropyNeighborhood
#print axioms actual_cross_window_lifted_isotropy_carrier
#print axioms exists_actual_paired_invariant_image_shrink
end CannasHarness.Smooth.Ch30ActualCoarseBetaAgreement
