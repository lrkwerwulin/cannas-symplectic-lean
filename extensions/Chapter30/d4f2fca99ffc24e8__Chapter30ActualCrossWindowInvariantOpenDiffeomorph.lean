import CannasHarness.Chapter30ActualCrossWindowFiniteInvariantShrink

/-! Shrink a genuine smooth local branch to a true injective
finite-invariant open source and its actual invariant open image.
The map and symplectic identity are on these actual smooth slice
lifts only, not on a claimed manifold quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow
open Ch30ActualNativeOrbitWindow Ch30FiniteCoverVolume

section Open
variable {V L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace L] [ChartedSpace V L]

private theorem actual_cross_window_open_val_isLocalDiffeomorph (P : Opens L) :
    IsLocalDiffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (Subtype.val : P→L) := by
  intro x
  let Q := actualNativeOpenInclusionPartial (E:=V) P x
  have hx : x∈Q.source := by
    rw [actual_native_open_inclusion_partial_source (E:=V)]
    exact mem_univ _
  exact ⟨Q,hx,fun _ _=>rfl⟩
end Open

variable {G H D E K₁ K₂ L₁ L₂ M : Type*} [CommGroup G] [Group H]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [TopologicalSpace L₁] [ChartedSpace K₁ L₁]
  [NormedAddCommGroup K₂] [NormedSpace ℝ K₂] [TopologicalSpace L₂] [ChartedSpace K₂ L₂]
  [MulAction H L₁] [MulAction H L₂]
local notation "IK₁" => 𝓘(ℝ,K₁)
local notation "IK₂" => 𝓘(ℝ,K₂)
variable {ψ : SmoothAction D G E M} {a₁ : L₁→M} {a₂ : L₂→M}
  {g : G} {u : L₁} {v : L₂}
  (A : ActualCrossWindowPhaseLift (K₁:=K₁) (K₂:=K₂) ψ a₁ a₂ g u v)

structure ActualCrossWindowInvariantOpenDiffeomorph where
  source : Opens L₁
  center_mem : u∈source
  subset_domain : (source:Set L₁)⊆A.domain
  source_invariant : ∀ (k : H) (x : L₁),k•x∈source ↔ x∈source
  target : Opens L₂
  target_invariant : ∀ (k : H) (y : L₂),k•y∈target ↔ y∈target
  diffeo : Diffeomorph 𝓘(ℝ,K₁) 𝓘(ℝ,K₂) source target ∞
  forward_eq : ∀ x : source,(diffeo x).val=A.lift ⟨x.val,subset_domain x.property⟩
  target_center : (diffeo ⟨u,center_mem⟩).val=v
  equivariant : ∀ (k : H) (x : source),
    (diffeo ⟨k•x.val,(source_invariant k x.val).mpr x.property⟩).val=k•(diffeo x).val

section Shrink
variable [Finite H]

theorem exists_actual_cross_window_invariant_open_diffeomorph
    (U : ActualCrossWindowFiniteInvariantLift (H:=H) A)
    (hA : IsLocalDiffeomorph IK₁ IK₂ ∞ A.lift)
    (hu : ∀ k : H,k•u=u) (hS : ∀ k : H,Continuous (fun x : L₁=>k•x))
    (N₁ : Opens L₁) (N₂ : Opens L₂) (hN₁ : u∈N₁) (hN₂ : v∈N₂) :
    ∃ Q : ActualCrossWindowInvariantOpenDiffeomorph (H:=H) A,
      (Q.source:Set L₁)⊆N₁ ∧ (Q.target:Set L₂)⊆N₂ := by
  let p : A.domain := ⟨u,A.center_mem⟩
  obtain ⟨C,hp,hEq⟩ := hA p
  let i₀ : A.domain→L₁ := Subtype.val
  let R : Set A.domain := (C.source ∩ i₀⁻¹'((U.carrier:Set L₁)∩N₁)) ∩ A.lift⁻¹'(N₂:Set L₂)
  have hR : IsOpen R := (C.open_source.inter
    ((U.carrier.isOpen.inter N₁.isOpen).preimage continuous_subtype_val)).inter
      (N₂.isOpen.preimage A.lift_smooth.continuous)
  have hpR : p∈R := by
    refine ⟨⟨hp,U.center_mem,hN₁⟩,?_⟩
    change A.lift p∈N₂
    rw [A.lift_center]
    exact hN₂
  let B : Opens L₁ := ⟨i₀ '' R,A.domain.isOpen.isOpenMap_subtype_val R hR⟩
  obtain ⟨T,ht,hTB,hIT⟩ := exists_actual_finite_fixed_open_shrink u hu hS B ⟨p,hpR,rfl⟩
  have hSub : (T:Set L₁)⊆A.domain := fun x hx=>by
    obtain ⟨y,_,rfl⟩ := hTB hx
    exact y.property
  let j : T→A.domain := fun x=>⟨x.val,hSub x.property⟩
  have hJR (x : T) : j x∈R := by
    obtain ⟨y,hy,hey⟩ := hTB x.property
    have he : j x=y := Subtype.ext hey.symm
    exact he.symm ▸ hy
  have hj : IsLocalDiffeomorph IK₁ IK₁ ∞ j :=
    actual_native_local_diff_lift_open_target IK₁ A.domain j
      (actual_cross_window_open_val_isLocalDiffeomorph (V:=K₁) T)
  let b : T→L₂ := A.lift∘j
  have hb : IsLocalDiffeomorph IK₁ IK₂ ∞ b := fun x=>(hj x).comp IK₂ L₂ (hA (j x))
  have hInject : Injective b := by
    intro x y h
    have hX := (hJR x).1.1
    have hY := (hJR y).1.1
    have he : C (j x)=C (j y) := (hEq hX).symm.trans (h.trans (hEq hY))
    exact Subtype.ext (congrArg i₀ (C.toPartialEquiv.injOn hX hY he))
  have hAct (k : H) (x : T) : b ⟨k•x.val,(hIT k x.val).mpr x.property⟩=k•b x :=
    (U.agrees k x.val (hJR x).1.2.1).2
  let V := hb.image
  have hIV' (k : H) (y : L₂) (hy : y∈V) : k•y∈V := by
    obtain ⟨x,rfl⟩ := hy
    exact ⟨⟨k•x.val,(hIT k x.val).mpr x.property⟩,hAct k x⟩
  have hIV (k : H) (y : L₂) : k•y∈V ↔ y∈V :=
    ⟨fun h=>by simpa only [inv_smul_smul] using hIV' k⁻¹ (k•y) h,hIV' k y⟩
  let d₀ : T→V := fun x=>⟨b x,mem_range_self x⟩
  have hd : IsLocalDiffeomorph IK₁ IK₂ ∞ d₀ := actual_native_local_diff_lift_open_target IK₁ V d₀ hb
  have hBij : Bijective d₀ := ⟨fun x y h=>hInject (congrArg Subtype.val h),fun y=>by
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩⟩
  let d := hd.diffeomorphOfBijective hBij
  refine ⟨⟨T,ht,hSub,hIT,V,hIV,d,fun _=>rfl,A.lift_center,hAct⟩,?_,?_⟩
  · intro x hx
    exact (hJR ⟨x,hx⟩).1.2.2
  · rintro y ⟨x,rfl⟩
    exact (hJR x).2
end Shrink

/-- The exact two signed forms on the actual open lift. This
does not put differential forms on the topological quotient. -/
theorem actual_cross_window_open_diffeomorph_signed_form
    (Q : ActualCrossWindowInvariantOpenDiffeomorph (H:=H) A)
    (β₁ : Form K₁ L₁ 2) (β₂ : Form K₂ L₂ 2)
    (hβ : Form.pullback (E:=K₁) A.lift β₂ =
      Form.pullback (E:=K₁) (Subtype.val : A.domain→L₁) β₁) :
    Form.pullback (E:=K₁) (Q.diffeo : Q.source→Q.target)
      (Form.pullback (E:=K₂) (Subtype.val : Q.target→L₂) β₂) =
    Form.pullback (E:=K₁) (Subtype.val : Q.source→L₁) β₁ := by
  let j : Q.source→A.domain := fun x=>⟨x.val,Q.subset_domain x.property⟩
  let i₁ : Q.source→L₁ := Subtype.val
  let i₂ : Q.target→L₂ := Subtype.val
  let i₀ : A.domain→L₁ := Subtype.val
  let f : Q.source→Q.target := Q.diffeo
  have hj : ContMDiff IK₁ IK₁ ∞ j :=
    (ContMDiff.subtypeVal_comp_iff A.domain j).mp contMDiff_subtype_val
  have hi₀ : ContMDiff IK₁ IK₁ ∞ i₀ := contMDiff_subtype_val
  have hi₂ : ContMDiff IK₂ IK₂ ∞ i₂ := contMDiff_subtype_val
  have hEq : i₂∘f=A.lift∘j := funext Q.forward_eq
  calc
    Form.pullback (E:=K₁) f (Form.pullback (E:=K₂) i₂ β₂) =
        Form.pullback (E:=K₁) (i₂∘f) β₂ :=
      (actual_native_cover_form_pullback_comp f i₂ Q.diffeo.contMDiff hi₂ β₂).symm
    _=Form.pullback (E:=K₁) (A.lift∘j) β₂ :=
      congrArg (fun a : Q.source→L₂=>Form.pullback (E:=K₁) a β₂) hEq
    _=Form.pullback (E:=K₁) j (Form.pullback (E:=K₁) A.lift β₂) :=
      actual_native_cover_form_pullback_comp j A.lift hj A.lift_smooth β₂
    _=Form.pullback (E:=K₁) j (Form.pullback (E:=K₁) i₀ β₁) := congrArg (Form.pullback (E:=K₁) j) hβ
    _=Form.pullback (E:=K₁) i₁ β₁ := (actual_native_cover_form_pullback_comp j i₀ hj hi₀ β₁).symm

#print axioms ActualCrossWindowInvariantOpenDiffeomorph
#print axioms exists_actual_cross_window_invariant_open_diffeomorph
#print axioms actual_cross_window_open_diffeomorph_signed_form
end CannasHarness.Smooth.Ch30ActualCrossWindow
