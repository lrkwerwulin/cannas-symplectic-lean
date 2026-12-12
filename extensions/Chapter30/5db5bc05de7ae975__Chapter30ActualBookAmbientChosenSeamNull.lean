import CannasHarness.Chapter30ActualBookAmbientAngleRectangleImage
import CannasHarness.Chapter30ActualLiouvilleChartSeam

/-! Nullness of the cut for the **same** chosen original
principal chart used in the coefficient calculation, on any
of its exact base-coordinate footprints. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold CannasHarness.Smooth.Ch30BookCircle
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {n : ℕ} {G F Z B M : Type*}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z]
  [TopologicalSpace B] [ChartedSpace (RealCoordinates (2*n)) B]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ B]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*(n+1))) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*(n+1))) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "E" => RealCoordinates (2*n)
local notation "V" => RealCoordinates (2*(n+1))
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IZ" => 𝓘(ℝ,F)
local notation "IP" => ModelWithCorners.prod IE IR
local notation "IT" => 𝓘(ℝ,F×ℝ)
variable {c : ℝ} {O : Opens M} {U : Opens B} {D : Opens Z}
local notation "J" => nativeMomentInterval c
local notation "X" => (U×actualBookOpenTurn)×J

/-- The omitted genuine section for this exact selected first
chart is null over every base-coordinate subset. It can be
returned to the local physical region without affecting its
original ambient Liouville measure. -/
theorem actual_book_ambient_chosen_principal_seam_null
    (hc : 0<c) (hU : Nonempty U) (b : B)
    (ψ : Diffeomorph IT IV (Z×J) O ∞)
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n:=n+1) w)
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=E) φ π)
    (j : ActualBookCircleMarking G) (s : U→Z) (d : Diffeomorph IP IZ (U×actualBookOpenTurn) D ∞)
    (hA : ∀ q : U×actualBookOpenTurn, (d q:Z)=φ.action (j.exp (q.2:ℝ)) (s q.1))
    (hP : ∀ q : U×actualBookOpenTurn, π (d q:Z)=(q.1:B))
    (hS : ∀ (z : Z) (hz : π z∈U), z∉D ↔ z=s ⟨π z,hz⟩)
    (A : Set E) (hA₀ : A⊆bookActualPrincipalBaseDomain (n:=n) U b) :
    η.measure ((fun q : Z×J => (ψ q:M)) ''
      {q | π q.1∈(chartAt E b).symm '' A ∧ q.1∉D})=0 := by
  obtain ⟨r,_,_,hR⟩ := actual_principal_rotated_chart_half_turn φ π hπ j s d hA hP
  obtain ⟨e,hSour,he,hChart⟩ := actual_book_ambient_angle_chart_of_principal hc hU b r ψ
  let L := bookAmbientAngleClockCoordinates n
  let C := chartAt E b
  let K : V→L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ E ℝ).comp
    ((ContinuousLinearMap.fst ℝ (E×ℝ) ℝ).comp L.toContinuousLinearMap)
  have hK : K≠0 := by
    have hone : K (L.symm ((0,1),0))=1 := by
      change (L (L.symm ((0,1),0))).1.2=1
      rw [L.apply_symm_apply]
    intro h
    rw [h] at hone
    exact zero_ne_one hone
  let W : Set ℝ := {1/2}
  let I : Set ℝ := Ioo (-c) c
  let P : Set V := L ⁻¹' ((A×ˢW)×ˢI)
  have hW : W⊆Ioo 0 1 := by
    intro t ht
    have h : t=1/2 := mem_singleton_iff.mp ht
    rw [h]
    exact actualBookHalfTurn.2
  have hP₀ : P⊆e.source∩{z | K z=1/2} := by
    intro x hx
    refine ⟨?_,?_⟩
    · rw [hSour,actual_book_angle_clock_parameter_source]
      exact ⟨⟨hA₀ hx.1.1,hW hx.1.2⟩,hx.2⟩
    · change (L x).1.2=1/2
      exact mem_singleton_iff.mp hx.1.2
  let g : X→M := fun q => (ψ (r q.1,q.2):M)
  let Q : Set X := {q : X | (q.1.1:B)∈C.symm '' A ∧ (q.1.2:ℝ)∈W ∧ (q.2:ℝ)∈I}
  have hImg : e '' P=g '' Q :=
    actual_book_ambient_angle_chart_rectangle_image hc hU b r ψ e hSour hChart A W I hA₀ hW (Subset.refl _)
  let f : Z×J→M := fun q => (ψ q:M)
  let S : Set (Z×J) := {q | π q.1∈C.symm '' A ∧ q.1∉D}
  have hSub : f '' S⊆e '' P := by
    rw [hImg]
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨a,ha,hEq⟩ := hz.1
    have hy : π z.1∈U := hEq ▸ (hA₀ ha).2
    let v : U×actualBookOpenTurn := (⟨π z.1,hy⟩,actualBookHalfTurn)
    have hvA : (v.1:B)∈C.symm '' A := ⟨a,ha,hEq⟩
    have hv : (v.2:ℝ)=1/2 := rfl
    have hr : (r v:Z)=z.1 :=
      ((hR v).mpr hv).trans ((hS z.1 hy).mp hz.2).symm
    let p : X := (v,z.2)
    refine ⟨p,⟨hvA,mem_singleton_iff.mpr hv,z.2.2⟩,?_⟩
    change (ψ (r v,z.2):M)=(ψ z:M)
    rw [hr]
  change η.measure (f '' S)=0
  exact measure_mono_null (hSub.trans (image_mono hP₀))
    (actual_book_liouville_chart_affine_seam_null (n:=n+1) w η e he K hK (1/2))

#print axioms actual_book_ambient_chosen_principal_seam_null
end CannasHarness.Smooth.Ch30BookCircle
