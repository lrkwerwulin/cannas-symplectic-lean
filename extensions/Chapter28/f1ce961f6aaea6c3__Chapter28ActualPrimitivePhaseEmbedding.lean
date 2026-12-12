import CannasHarness.Chapter28ActualSignedMomentPhaseMatch
import CannasHarness.Chapter27ActualIntegerTorusHom

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Topology
open scoped BigOperators Manifold ContDiff
namespace CannasHarness.Chapter28ActualPrimitivePhaseEmbedding
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold

variable {N I K : Type} [Fintype N] [Fintype I] [DecidableEq K]
variable (H : Subgroup (N→Circle)) (χ : H≃*(K→Circle))
variable (b : I→N→ℤ) (e:I≃K)
variable (hLine : ∀i:I,∀t:ℝ,actualTorusPeriodization (t•realIntegerLatticePoint (b i))∈H)
variable (hPhase : ∀i:I,∀t:ℝ,
  χ (⟨actualTorusPeriodization (t•realIntegerLatticePoint (b i)),hLine i t⟩:H)=
    Pi.mulSingle (M:=fun _:K↦Circle) (e i) (Circle.exp (2*Real.pi*t)))

omit [Fintype N] [Fintype I] in
include hPhase in
/-- All phases of the genuine embedded primitive circle, not only
a native derivative or fixed half of its period window. -/
theorem actualPrimitivePhase_allCircle (i:I) (z:Circle) :
    ∃ g:H,(∀k:N,g.val k=z^(b i k)) ∧
      χ g=Pi.mulSingle (M:=fun _:K↦Circle) (e i) z := by
  obtain ⟨t,ht⟩ := periodOneCircle_surjective_open.1 z
  refine ⟨⟨actualTorusPeriodization (t•realIntegerLatticePoint (b i)),hLine i t⟩,?_,?_⟩
  · intro k
    change Circle.exp (2*Real.pi*(t*(b i k:ℝ)))=z^(b i k)
    rw [←ht,periodOneCircle,←Circle.exp_intCast_mul]
    congr 1
    ring
  · rw [hPhase]
    exact congrArg (Pi.mulSingle (M:=fun _:K↦Circle) (e i)) ht

include hPhase in
/-- The phase-equivalence inverse is literally the original ambient
book active monomial map. In particular the whole embedded H is
covered; no supplied equality of stabilizer subgroups is used. -/
theorem actualPrimitivePhase_embedding_value (a:I→Circle) :
    (χ.symm (fun k↦a (e.symm k))).val=
      integerTorusHom (fun k i↦b i k) a := by
  classical
  choose g hAmbient hχ using fun i:I↦actualPrimitivePhase_allCircle H χ b e hLine hPhase i (a i)
  let G : H := ∏ i,g i
  have hg : χ G=(fun k↦a (e.symm k)) := by
    funext k
    let j := e.symm k
    change χ (∏ i,g i) k=a j
    rw [map_prod,Fintype.prod_apply]
    rw [Finset.prod_eq_single j]
    · rw [hχ j]
      have he : e j=k := e.apply_symm_apply k
      rw [he,Pi.mulSingle_eq_same]
    · intro i _ hi
      rw [hχ i]
      have hn : k≠e i := fun h↦hi (e.injective (h.symm.trans (e.apply_symm_apply k).symm))
      exact Pi.mulSingle_eq_of_ne hn _
    · simp
  have he : χ.symm (fun k↦a (e.symm k))=G := by
    rw [←hg,χ.symm_apply_apply]
  rw [he]
  funext k
  change (∏ i,g i).val k=∏ i,a i^(b i k)
  let eval : H→*Circle :=
    { toFun := fun x↦x.val k, map_one' := rfl, map_mul' := fun _ _↦rfl }
  change eval (∏ i,g i)=_
  rw [map_prod]
  exact Finset.prod_congr rfl (fun i _↦hAmbient i k)

include hPhase in
/-- Actual book active torus image equals the original full native
stabilizer as subsets of the unchanged stock ambient torus. -/
theorem actualPrimitivePhase_embedding_range :
    range (integerTorusHom (fun k i↦b i k))=(H:Set (N→Circle)) := by
  ext h
  constructor
  · rintro ⟨a,rfl⟩
    rw [←actualPrimitivePhase_embedding_value H χ b e hLine hPhase a]
    exact (χ.symm _).property
  · intro hh
    let h₀ : H := ⟨h,hh⟩
    let a : I→Circle := fun i↦χ h₀ (e i)
    refine ⟨a,?_⟩
    rw [←actualPrimitivePhase_embedding_value H χ b e hLine hPhase a]
    have hχ₀ : (fun k↦a (e.symm k))=χ h₀ := funext (fun k↦congrArg (χ h₀) (e.apply_symm_apply k))
    rw [hχ₀,χ.symm_apply_apply]

include hPhase in
/-- The same embedded active block is a faithful genuine stock
smooth embedding (topological closed embedding in this statement). -/
theorem actualPrimitivePhase_embedding_closed :
    IsClosedEmbedding (integerTorusHom (fun k i↦b i k) : (I→Circle)→(N→Circle)) := by
  have hi : Injective (integerTorusHom (fun k i↦b i k) : (I→Circle)→(N→Circle)) := by
    intro a a' h
    have hS : χ.symm (fun k↦a (e.symm k))=χ.symm (fun k↦a' (e.symm k)) := by
      apply Subtype.ext
      rw [actualPrimitivePhase_embedding_value H χ b e hLine hPhase,
        actualPrimitivePhase_embedding_value H χ b e hLine hPhase,h]
    have hx := χ.symm.injective hS
    funext i
    simpa only [e.symm_apply_apply] using congrFun hx (e i)
  letI := standardCircleProductChartedSpace I
  letI := standardCircleProductChartedSpace N
  exact (integerTorusHom_smooth (fun k i↦b i k)).continuous.isClosedEmbedding hi

end CannasHarness.Chapter28ActualPrimitivePhaseEmbedding

