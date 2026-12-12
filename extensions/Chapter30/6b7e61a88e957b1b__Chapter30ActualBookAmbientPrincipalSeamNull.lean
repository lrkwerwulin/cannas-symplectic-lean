import CannasHarness.Chapter30ActualBookAmbientAngleChart
import CannasHarness.Chapter30ActualLiouvilleChartSeam

/-! On the original ambient exact 30.6 band, the omitted
principal angle section over an actual ordinary base-chart patch
has zero mass for the original bundled Liouville measure.
The true rotated chart and its affine parameter level identify
that geometric section with a genuine ambient chart hyperplane. -/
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
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace ℝ G]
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
variable {c : ℝ} {O : Opens M}
local notation "J" => nativeMomentInterval c

/-- Actual original Liouville-null overlap loss when removing
the circle cut. The supplied band map is a genuine native
diffeomorphism to an open ambient subset; no measure
identification along it is needed for this nullness. -/
theorem actual_book_ambient_principal_seam_null
    (hc : 0<c) (ψ : Diffeomorph IT IV (Z×J) O ∞)
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n:=n+1) w)
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=E) φ π)
    (j : ActualBookCircleMarking G) (b : B) :
    ∃ (U : Opens B) (D : Opens Z)
      (d : Diffeomorph IP IZ (U×actualBookOpenTurn) D ∞),
      b∈U ∧
      (∀ q : U×actualBookOpenTurn, π (d q:Z)=(q.1:B)) ∧
      η.measure ((fun q : Z×J => (ψ q:M)) ''
        {q | π q.1∈U ∧ π q.1∈(chartAt E b).source ∧ q.1∉D})=0 := by
  obtain ⟨U,D,W,d,r,hb,hPR,hS⟩ := actual_principal_original_seam_is_rotated_slice φ π hπ j b
  let C := chartAt E b
  have hU : Nonempty U := ⟨⟨b,hb⟩⟩
  obtain ⟨e,hE,he,hChart⟩ := actual_book_ambient_angle_chart_of_principal hc hU b r ψ
  let p := actualBookAngleClockParameters (n:=n) U hU b c hc
  let L := bookAmbientAngleClockCoordinates n
  let A : V→L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ E ℝ).comp
    ((ContinuousLinearMap.fst ℝ (E×ℝ) ℝ).comp L.toContinuousLinearMap)
  have hOne : A (L.symm ((0,1),0))=1 := by
    change (L (L.symm ((0,1),0))).1.2=1
    rw [L.apply_symm_apply]
  have hA : A≠0 := by
    intro h
    rw [h] at hOne
    exact zero_ne_one hOne
  let f : Z×J→M := fun q => (ψ q:M)
  let S : Set (Z×J) := {q | π q.1∈U ∧ π q.1∈C.source ∧ q.1∉D}
  have hAB (x : V) : A x=(L x).1.2 := rfl
  have hSource :
      e.source=L ⁻¹' ((bookActualPrincipalBaseDomain (n:=n) U b×ˢIoo 0 1)×ˢIoo (-c) c) :=
    hE.trans (actual_book_angle_clock_parameter_source (n:=n) U hU b c hc)
  have hImg : f '' S=e '' (e.source∩{x | A x=1/2}) := by
    ext m
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hz : q.1∈{z : Z | π z∈U ∧ z∉D} := ⟨hq.1,hq.2.2⟩
      rw [hS] at hz
      obtain ⟨v,hv,hr⟩ := hz
      change (r v:Z)=q.1 at hr
      change (v.2:ℝ)=1/2 at hv
      let y : (E×ℝ)×ℝ := ((C (π q.1),1/2),(q.2:ℝ))
      let x := L.symm y
      have hLx : L x=y := L.apply_symm_apply y
      have hbU : C (π q.1)∈bookActualPrincipalBaseDomain (n:=n) U b := by
        refine ⟨C.map_source hq.2.1,?_⟩
        change C.symm (C (π q.1))∈U
        rw [C.left_inv hq.2.1]
        exact hq.1
      have hx : x∈e.source := by
        rw [hSource]
        change L x∈((bookActualPrincipalBaseDomain (n:=n) U b×ˢIoo 0 1)×ˢIoo (-c) c)
        rw [hLx]
        exact ⟨⟨hbU,actualBookHalfTurn.2⟩,q.2.2⟩
      have hp : x∈p.source := hE ▸ hx
      have hP := actual_book_angle_clock_parameter_apply (n:=n) U hU b c hc x hp
      change ((p x).1.1:B)=C.symm (L x).1.1 ∧ ((p x).1.2:ℝ)=(L x).1.2 ∧ ((p x).2:ℝ)=(L x).2 at hP
      rw [hLx] at hP
      have hBase : ((p x).1.1:B)=(v.1:B) := by
        have hR := (hPR v).2
        rw [hr] at hR
        exact hP.1.trans ((C.left_inv hq.2.1).trans hR)
      have hvP : (p x).1=v := by
        refine Prod.ext (Subtype.ext hBase) (Subtype.ext ?_)
        exact hP.2.1.trans hv.symm
      have htP : (p x).2=q.2 := Subtype.ext hP.2.2
      refine ⟨x,⟨hx,?_⟩,?_⟩
      · change A x=1/2
        rw [hAB,hLx]
      · rw [hChart x hx,hvP,htP]
        have hh : ((r v:Z),q.2)=q := by
          refine Prod.ext ?_ ?_
          · exact hr
          · rfl
        exact congrArg f hh
    · rintro ⟨x,⟨hx,hAeq⟩,rfl⟩
      have hp : x∈p.source := hE ▸ hx
      have hP := actual_book_angle_clock_parameter_apply (n:=n) U hU b c hc x hp
      change ((p x).1.1:B)=C.symm (L x).1.1 ∧ ((p x).1.2:ℝ)=(L x).1.2 ∧ ((p x).2:ℝ)=(L x).2 at hP
      let v := (p x).1
      let q : Z×J := (r v,(p x).2)
      have hv : (v.2:ℝ)=1/2 := hP.2.1.trans hAeq
      have hz : (r v:Z)∈{z : Z | π z∈U ∧ z∉D} := by
        rw [hS]
        exact ⟨v,hv,rfl⟩
      have hx' := hx
      rw [hSource] at hx'
      have hy : (L x).1.1∈C.target := hx'.1.1.1
      have hPc : π (r v:Z)∈C.source := by
        rw [(hPR v).2]
        change ((p x).1.1:B)∈C.source
        rw [hP.1]
        exact C.map_target hy
      exact ⟨q,⟨hz.1,hPc,hz.2⟩,(hChart x hx).symm⟩
  refine ⟨U,D,d,hb,fun q => (hPR q).1,?_⟩
  change η.measure (f '' S)=0
  rw [hImg]
  exact actual_book_liouville_chart_affine_seam_null (n:=n+1) w η e he A hA (1/2)

#print axioms actual_book_ambient_principal_seam_null
end CannasHarness.Smooth.Ch30BookCircle
