import CannasHarness.Chapter30ActualCrossWindowLiteralPhaseLift

/-! A simultaneously chosen ordinary open neighborhood where the
true local phase lift intertwines the two actions of the same
finite point stabilizer. No effectiveness or linearity assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow

section FiniteOpen
variable {H L : Type*} [Group H] [Finite H] [TopologicalSpace L] [MulAction H L]

/-- Only the finite family of open translates is used at a
fixed point. No Hausdorff separation condition is needed here. -/
theorem exists_actual_finite_fixed_open_shrink
    (u : L) (hu : ∀ k : H,k•u=u) (hs : ∀ k : H,Continuous (fun x : L=>k•x))
    (B : Opens L) (hB : u∈B) :
    ∃ U : Opens L,u∈U ∧ (U:Set L)⊆B ∧ ∀ (k : H) x,k•x∈U ↔ x∈U := by
  let T : Set L := ⋂ k : H,(fun x : L=>k•x)⁻¹'(B:Set L)
  have hT : IsOpen T := isOpen_iInter_of_finite fun k=>B.isOpen.preimage (hs k)
  have ht : u∈T := by
    refine Set.mem_iInter.mpr fun k=>?_
    change k•u∈B
    rw [hu k]
    exact hB
  have hSub : T⊆B := fun x hx=>by
    have h : (1:H)•x∈B := Set.mem_iInter.mp hx 1
    change x∈B
    simpa only [one_smul] using h
  have hAct (k : H) (x : L) (hx : x∈T) : k•x∈T := by
    apply Set.mem_iInter.mpr
    intro b
    change b•(k•x)∈B
    rw [←mul_smul]
    exact Set.mem_iInter.mp hx (b*k)
  have hInv (k : H) (x : L) : k•x∈T ↔ x∈T :=
    ⟨fun hx=>by simpa only [inv_smul_smul] using hAct k⁻¹ (k•x) hx,hAct k x⟩
  exact ⟨⟨T,hT⟩,ht,hSub,hInv⟩
end FiniteOpen

section Lift
variable {G H D E K₁ K₂ L₁ L₂ M : Type*} [CommGroup G] [Group H]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [TopologicalSpace L₁] [ChartedSpace K₁ L₁]
  [NormedAddCommGroup K₂] [NormedSpace ℝ K₂] [TopologicalSpace L₂] [ChartedSpace K₂ L₂]
  [MulAction H L₁] [MulAction H L₂]
variable {ψ : SmoothAction D G E M} {a₁ : L₁→M} {a₂ : L₂→M}
  {g : G} {u : L₁} {v : L₂}
  (A : ActualCrossWindowPhaseLift (K₁:=K₁) (K₂:=K₂) ψ a₁ a₂ g u v)

structure ActualCrossWindowFiniteInvariantLift where
  carrier : Opens L₁
  center_mem : u∈carrier
  subset_domain : (carrier:Set L₁)⊆(A.domain:Set L₁)
  invariant : ∀ (k : H) (x : L₁),k•x∈carrier ↔ x∈carrier
  agrees : ∀ (k : H) (x : L₁) (hx : x∈carrier),
    let y : A.domain := ⟨x,subset_domain hx⟩
    let z : A.domain := ⟨k•x,subset_domain ((invariant k x).mpr hx)⟩
    A.phase z=A.phase y ∧ A.lift z=k•A.lift y

variable [Finite H]

theorem exists_actual_cross_window_finite_invariant_lift
    (i : H→*G)
    (hFix₁ : ∀ k : H,k•u=u) (hFix₂ : ∀ k : H,k•v=v)
    (hC₁ : ∀ k : H,Continuous (fun x : L₁=>k•x))
    (hC₂ : ∀ k : H,Continuous (fun y : L₂=>k•y))
    (hEq₁ : ∀ (k : H) x,a₁ (k•x)=ψ.action (i k) (a₁ x))
    (hEq₂ : ∀ (k : H) y,a₂ (k•y)=ψ.action (i k) (a₂ y))
    (B : Opens (G×L₂)) (hB : ((1:G),v)∈B)
    (hI : InjOn (fun t : G×L₂=>ψ.action t.1 (a₂ t.2)) (B:Set (G×L₂))) :
    Nonempty (ActualCrossWindowFiniteInvariantLift (H:=H) A) := by
  let T : Set A.domain := ⋂ k : H,(fun x : A.domain=>(A.phase x,k•A.lift x))⁻¹'(B:Set (G×L₂))
  have hT : IsOpen T := isOpen_iInter_of_finite fun k=>B.isOpen.preimage
    (A.phase_smooth.continuous.prodMk ((hC₂ k).comp A.lift_smooth.continuous))
  let p : A.domain := ⟨u,A.center_mem⟩
  have hp : p∈T := by
    refine Set.mem_iInter.mpr fun k=>?_ 
    change (A.phase p,k•A.lift p)∈B
    rw [A.phase_center,A.lift_center,hFix₂]
    exact hB
  let V : Opens L₁ := ⟨(Subtype.val : A.domain→L₁) '' T,A.domain.isOpen.isOpenMap_subtype_val T hT⟩
  have hv : u∈V := ⟨p,hp,rfl⟩
  obtain ⟨U,hu,hUV,hInv⟩ := exists_actual_finite_fixed_open_shrink u hFix₁ hC₁ V hv
  have hSub : (U:Set L₁)⊆(A.domain:Set L₁) := fun x hx=>by
    obtain ⟨a,_,rfl⟩ := hUV hx
    exact a.property
  have hMember (x : L₁) (hx : x∈U) (k : H) :
      (A.phase ⟨x,hSub hx⟩,k•A.lift ⟨x,hSub hx⟩)∈B := by
    obtain ⟨a,ha,he⟩ := hUV hx
    have h : (A.phase a,k•A.lift a)∈B := Set.mem_iInter.mp ha k
    have hxA : (⟨x,hSub hx⟩ : A.domain)=a := Subtype.ext he.symm
    simpa only [hxA] using h
  refine ⟨⟨U,hu,hSub,hInv,fun k x hx=>?_⟩⟩
  let y : A.domain := ⟨x,hSub hx⟩
  let z : A.domain := ⟨k•x,hSub ((hInv k x).mpr hx)⟩
  have hY : (A.phase y,k•A.lift y)∈B := hMember x hx k
  have hZ : (A.phase z,A.lift z)∈B := by
    simpa only [one_smul] using hMember (k•x) ((hInv k x).mpr hx) (1:H)
  have hComm (a b : G) (q : M) : ψ.action a (ψ.action b q)=ψ.action b (ψ.action a q) := by
    rw [←ψ.mul,←ψ.mul,mul_comm a b]
  have he : ψ.action (A.phase z) (a₂ (A.lift z)) =
      ψ.action (A.phase y) (a₂ (k•A.lift y)) := calc
    _ = ψ.action g (a₁ (k•x)) := A.original_anchor z
    _ = ψ.action g (ψ.action (i k) (a₁ x)) := congrArg (ψ.action g) (hEq₁ k x)
    _ = ψ.action (i k) (ψ.action g (a₁ x)) := hComm _ _ _
    _ = ψ.action (i k) (ψ.action (A.phase y) (a₂ (A.lift y))) :=
      congrArg (ψ.action (i k)) (A.original_anchor y).symm
    _ = ψ.action (A.phase y) (ψ.action (i k) (a₂ (A.lift y))) := hComm _ _ _
    _ = ψ.action (A.phase y) (a₂ (k•A.lift y)) := congrArg (ψ.action (A.phase y)) (hEq₂ k (A.lift y)).symm
  have hf := hI hZ hY he
  exact ⟨congrArg Prod.fst hf,congrArg Prod.snd hf⟩

end Lift
#print axioms exists_actual_finite_fixed_open_shrink
#print axioms ActualCrossWindowFiniteInvariantLift
#print axioms exists_actual_cross_window_finite_invariant_lift
end CannasHarness.Smooth.Ch30ActualCrossWindow
