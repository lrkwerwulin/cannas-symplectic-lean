import CannasHarness.Chapter30ActualCrossWindowInvariantQuotient

/-! Use the real finite common group to cut down the actual
diffeomorphism to invariant opens. Each open is the full
inverse image of the SAME smaller open orbit patch, not a
possibly unsaturated chart piece. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Topology TopologicalSpace
namespace CannasHarness.Smooth.Ch30ActualInvariantBeta
open Ch30ActualCrossWindow

variable {K L₁ L₂ Q : Type*} [Group K]
  [TopologicalSpace L₁] [TopologicalSpace L₂] [TopologicalSpace Q]
  [MulAction K L₁] [MulAction K L₂]

/-- The two actual saturated opens and the true common quotient
patch are part of one witness. -/
structure ActualInvariantBetaQuotientShrink
    (K : Type*) [Group K] [MulAction K L₁] [MulAction K L₂]
    (f : L₁→L₂) (p₁ : L₁→Q) (p₂ : L₂→Q) (x : L₁) where
  left : Opens L₁
  right : Opens L₂
  carrier : Opens Q
  center : x∈left
  left_invariant : ∀ (k : K) y,k•y∈left ↔ y∈left
  right_invariant : ∀ (k : K) y,k•y∈right ↔ y∈right
  exact_lift_image : (right:Set L₂)=f '' (left:Set L₁)
  left_image : p₁ '' (left:Set L₁)=(carrier:Set Q)
  right_image : p₂ '' (right:Set L₂)=(carrier:Set Q)
  left_saturated : p₁ ⁻¹' (carrier:Set Q)=(left:Set L₁)
  right_saturated : p₂ ⁻¹' (carrier:Set Q)=(right:Set L₂)

omit [TopologicalSpace Q] in
theorem actual_invariant_orbit_saturated {L : Type*} [MulAction K L]
    (p : L→Q) (hF : ∀ x y,p x=p y ↔ x∈MulAction.orbit K y)
    (V : Set L) (hV : ∀ (k : K) y,k•y∈V ↔ y∈V) :
    p ⁻¹' (p '' V)=V := by
  ext y
  constructor
  · rintro ⟨x,hx,hxy⟩
    obtain ⟨k,rfl⟩ := (hF y x).mp hxy.symm
    exact (hV k x).mpr hx
  · intro hy
    exact ⟨y,hy,rfl⟩

theorem exists_actual_invariant_beta_quotient_shrink [Finite K]
    (f : L₁≃ₜ L₂) (hf : ∀ (k : K) x,f (k•x)=k•f x)
    (p₁ : L₁→Q) (p₂ : L₂→Q) (hO : IsOpenMap p₁) (hπ : p₂∘f=p₁)
    (hF₁ : ∀ x y,p₁ x=p₁ y ↔ x∈MulAction.orbit K y)
    (hF₂ : ∀ x y,p₂ x=p₂ y ↔ x∈MulAction.orbit K y)
    (x : L₁) (hx : ∀ k : K,k•x=x)
    (hC : ∀ k : K,Continuous (fun y : L₁=>k•y))
    (B₁ : Opens L₁) (B₂ : Opens L₂) (h₁ : x∈B₁) (h₂ : f x∈B₂) :
    ∃ S : ActualInvariantBetaQuotientShrink K f p₁ p₂ x,
      (S.left:Set L₁)⊆B₁ ∧ (S.right:Set L₂)⊆B₂ := by
  let B : Opens L₁ := ⟨(B₁:Set L₁) ∩ f ⁻¹' (B₂:Set L₂),
    B₁.isOpen.inter (B₂.isOpen.preimage f.continuous)⟩
  obtain ⟨U,hu,hU,hInv⟩ := exists_actual_finite_fixed_open_shrink x hx hC B ⟨h₁,h₂⟩
  let V : Opens L₂ := ⟨f '' (U:Set L₁),f.isOpenMap _ U.isOpen⟩
  let O : Opens Q := ⟨p₁ '' (U:Set L₁),hO _ U.isOpen⟩
  have hAct (k : K) (y : L₂) (hy : y∈V) : k•y∈V := by
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨k•z,(hInv k z).mpr hz,hf k z⟩
  have hInv₂ (k : K) (y : L₂) : k•y∈V ↔ y∈V :=
    ⟨fun h=>by simpa only [inv_smul_smul] using hAct k⁻¹ (k•y) h,hAct k y⟩
  have hImage₂ : p₂ '' (V:Set L₂)=(O:Set Q) := by
    change p₂ '' (f '' (U:Set L₁))=p₁ '' (U:Set L₁)
    rw [image_image]
    change (p₂∘f) '' (U:Set L₁)=_
    rw [hπ]
  have hSat₂ : p₂ ⁻¹' (O:Set Q)=(V:Set L₂) := by
    rw [←hImage₂,actual_invariant_orbit_saturated p₂ hF₂ _ hInv₂]
  refine ⟨⟨U,V,O,hu,hInv,hInv₂,rfl,rfl,hImage₂,
    actual_invariant_orbit_saturated p₁ hF₁ _ hInv,hSat₂⟩,
    fun y hy=>(hU hy).1,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (hU hy).2

section Projection
variable {L : Type*} [TopologicalSpace L] [MulAction K L]

/-- Literal restriction to the new open quotient patch. -/
def actualShrunkenOrbitMap (p : L→Q) (U : Opens L) (O : Opens Q)
    (hImage : p '' (U:Set L)=(O:Set Q)) (x : U) : O :=
  ⟨p x.val,by
    change p x.val∈(O:Set Q)
    rw [←hImage]
    exact ⟨x.val,x.property,rfl⟩⟩

theorem actual_shrunken_orbit_map_open_quotient
    (p : L→Q) (hp : Continuous p) (ho : IsOpenMap p) (U : Opens L) (O : Opens Q)
    (hImage : p '' (U:Set L)=(O:Set Q)) :
    IsOpenQuotientMap (actualShrunkenOrbitMap p U O hImage) := by
  refine ⟨?_,(hp.comp continuous_subtype_val).subtype_mk _,
    (ho.comp U.isOpen.isOpenMap_subtype_val).subtype_mk _⟩
  intro y
  have hy : y.val∈p '' (U:Set L) := by
    rw [hImage]
    exact y.property
  obtain ⟨x,hx,he⟩ := hy
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

theorem actual_shrunken_orbit_map_fibres
    (p : L→Q) (hF : ∀ x y,p x=p y ↔ x∈MulAction.orbit K y)
    (U : Opens L) (hU : ∀ (k : K) y,k•y∈U ↔ y∈U)
    (O : Opens Q) (hImage : p '' (U:Set L)=(O:Set Q)) :
    letI := actualCrossWindowInvariantOpenAction U hU
    ∀ x y : U,actualShrunkenOrbitMap p U O hImage x=actualShrunkenOrbitMap p U O hImage y ↔
      x∈MulAction.orbit K y := by
  letI := actualCrossWindowInvariantOpenAction U hU
  intro x y
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (hF x.val y.val).mp (congrArg Subtype.val h)
    exact ⟨k,Subtype.ext hk⟩
  · rintro ⟨k,hk⟩
    exact Subtype.ext ((hF x.val y.val).mpr ⟨k,congrArg Subtype.val hk⟩)
end Projection

#print axioms actual_invariant_orbit_saturated
#print axioms exists_actual_invariant_beta_quotient_shrink
#print axioms actual_shrunken_orbit_map_open_quotient
#print axioms actual_shrunken_orbit_map_fibres
end CannasHarness.Smooth.Ch30ActualInvariantBeta
