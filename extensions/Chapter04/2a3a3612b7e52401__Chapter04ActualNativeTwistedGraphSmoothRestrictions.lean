import CannasHarness.Chapter04ActualNativeEmbeddedCorestriction
import CannasHarness.Chapter04ActualNativeTwistedLagrangianImage

/-! The converse check in original §4.1: from literal equality of the
actual twisted image with the graph of a native diffeomorphism, obtain
both native projection diffeomorphisms on this same image subtype.
The inverse of the first projection is the actual graph insertion,
corestricted to the fixed induced atlas, not an assumed smooth lift. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Bundle Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch04ActualCotangentProduct
open CannasHarness.Chapter20NativeCotangentExtChartOverlap Ch04NativeEmbeddedCorestriction

universe u

variable {E F D X Y N : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
  [TopologicalSpace N] [ChartedSpace D N] [IsManifold 𝓘(ℝ,D) ∞ N]

local notation "TX" => NativeCot (E := E) (M := X)
local notation "TY" => NativeCot (E := F) (M := Y)
local notation "IX" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,CDual E)
local notation "IY" => ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,CDual F)
local notation "I" => ModelWithCorners.prod IX IY
local notation "ID" => 𝓘(ℝ,D)
local notation "P" => (TX × TY)

theorem nativeTwistedImage_actual_graph_smooth_projections (i : N → P)
    (hi : IsEmbedding i) (hs : ContMDiff ID I ∞ i)
    (hj : ∀ z, Injective (mfderiv ID I i z)) (φ : Diffeomorph IX IY TX TY ∞)
    (hGraph : Set.range (fun x : TX => (x,φ x)) =
      (nativeCotangentProductTwist : Diffeomorph I I P P ∞) '' Set.range i) :
    letI : ChartedSpace D (NativeTwistedImage i) := nativeTwistedImageChart (D := D) hi
    ∃ first : Diffeomorph ID IX (NativeTwistedImage i) TX ∞,
      ∃ second : Diffeomorph ID IY (NativeTwistedImage i) TY ∞,
        (∀ z, first z = z.val.1) ∧ (∀ z, second z = z.val.2) ∧
          (∀ p, second (first.symm p) = φ p) := by
  let Z := NativeTwistedImage i
  letI : ChartedSpace D Z := nativeTwistedImageChart (D := D) hi
  letI : IsManifold ID ∞ Z := nativeTwistedImage_isManifold hi
  letI : CompleteSpace D := FiniteDimensional.complete ℝ D
  letI : FiniteDimensional ℝ (CPhase E × CPhase F) := inferInstance
  let G : TX → P := fun x => (x,φ x)
  have hSet : Set.range G = Set.range (nativeTwistedEmbedding i) :=
    hGraph.trans (nativeTwistedEmbedding_range i).symm
  let GZ : TX → Z := fun x => ⟨G x,by
    change G x ∈ Set.range (nativeTwistedEmbedding i)
    rw [← hSet]
    exact Set.mem_range_self x⟩
  let j : Z → P := Subtype.val
  have hj0 : ContMDiff ID I ∞ j := nativeTwistedImage_inclusion_smooth hi hs
  have hj1 : ∀ z : Z, Injective (mfderiv ID I j z) :=
    nativeTwistedImage_inclusion_jet_injective hi hs hj
  have hG : ContMDiff IX I ∞ G := contMDiff_id.prodMk φ.contMDiff
  have hGZ0 : Continuous GZ := hG.continuous.subtype_mk _
  have hGZ1 : ContMDiff IX ID ∞ GZ :=
    native_continuous_lift_contMDiff_of_injective_ambient_jet hj0 hj1 hGZ0 hG
  have hzφ (z : Z) : φ z.val.1 = z.val.2 := by
    have hz : z.val ∈ Set.range G := hSet.symm ▸ z.property
    obtain ⟨x,hx⟩ := hz
    exact (congrArg (fun w : TX => φ w) (congrArg Prod.fst hx)).symm.trans (congrArg Prod.snd hx)
  have hF : ContMDiff I IX ∞ (Prod.fst : P → TX) := contMDiff_fst
  let L : Diffeomorph ID IX Z TX ∞ :=
    { toEquiv :=
        { toFun := fun z => z.val.1
          invFun := GZ
          left_inv := fun z => Subtype.ext (Prod.ext rfl (hzφ z))
          right_inv := fun _ => rfl }
      contMDiff_toFun := hF.comp hj0
      contMDiff_invFun := hGZ1 }
  let R : Diffeomorph ID IY Z TY ∞ := L.trans φ
  exact ⟨L,R,fun _ => rfl,hzφ,fun p => congrArg (fun x : TX => φ x) (L.apply_symm_apply p)⟩

#print axioms nativeTwistedImage_actual_graph_smooth_projections
end CannasHarness.Smooth.Ch04ActualCotangentProduct
