import CannasHarness.Chapter30ActualBookAngleClockParameters

/-! A true compact-cover Borel cell has its actual measurable
coordinate carrier in the original base atlas, and the exact
inverse image recovers the same cell. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Manifold TopologicalSpace MeasureTheory
namespace CannasHarness.Smooth.Ch30BookCircle

variable {n : ℕ} {B : Type*} [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2*n))) B] [MeasurableSpace B] [BorelSpace B]
local notation "E" => EuclideanSpace ℝ (Fin (2*n))

theorem actual_book_native_borel_cell_coordinates
    (U : Opens B) (b : B) (P : Set B)
    (hP : MeasurableSet P) (hPS : P⊆(U:Set B)∩(chartAt E b).source) :
    MeasurableSet ((chartAt E b) '' P) ∧
    (chartAt E b) '' P⊆bookActualPrincipalBaseDomain (n:=n) U b ∧
    (chartAt E b).symm '' ((chartAt E b) '' P)=P := by
  let C := chartAt E b
  let f : C.source→E := fun x => C x
  let i : C.source→B := Subtype.val
  let Q : Set C.source := i ⁻¹' P
  have hf : MeasurableEmbedding f :=
    (MeasurableEmbedding.subtype_coe C.open_target.measurableSet).comp
      C.toHomeomorphSourceTarget.measurableEmbedding
  have hQ : MeasurableSet Q := measurable_subtype_coe hP
  have hE : f '' Q=C '' P := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,(hPS hy).2⟩,hy,rfl⟩
  refine ⟨hE ▸ hf.measurableSet_image.mpr hQ,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    refine ⟨C.map_source (hPS hp).2,?_⟩
    change C.symm (C p)∈U
    rw [C.left_inv (hPS hp).2]
    exact (hPS hp).1
  · ext p
    constructor
    · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
      rw [C.left_inv (hPS hq).2]
      exact hq
    · intro hp
      exact ⟨C p,⟨p,hp,rfl⟩,C.left_inv (hPS hp).2⟩

#print axioms actual_book_native_borel_cell_coordinates
end CannasHarness.Smooth.Ch30BookCircle
