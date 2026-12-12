import CannasHarness.Chapter30ActualBookAngleClockParameterImage
import CannasHarness.Chapter30ActualBookAmbientAngleChart

/-! Exact image of the true original native angle-clock
Euclidean chart, not a supplied chart/image equivalence. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold CannasHarness.Smooth.Ch30BookCircle
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {n : ℕ} {B Z M F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z]
  [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin (2*n))) B]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2*(n+1)))) M]
local notation "E" => EuclideanSpace ℝ (Fin (2*n))
local notation "V" => EuclideanSpace ℝ (Fin (2*(n+1)))
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IZ" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR
local notation "IT" => 𝓘(ℝ,F×ℝ)
variable {c : ℝ} {U : Opens B} {D : Opens Z} {O : Opens M}
local notation "J" => nativeMomentInterval c
local notation "X" => (U×actualBookOpenTurn)×J

/-- Exact image of a genuine ambient coordinate rectangle,
including charts restricted to a singleton angle. -/
theorem actual_book_ambient_angle_chart_rectangle_image
    (hc : 0<c) (hU : Nonempty U) (b : B)
    (d : Diffeomorph IP IZ (U×actualBookOpenTurn) D ∞)
    (ψ : Diffeomorph IT IV (Z×J) O ∞)
    (e : OpenPartialHomeomorph V M)
    (hs : e.source=(actualBookAngleClockParameters (n:=n) U hU b c hc).source)
    (hChart : ∀ y∈e.source, let q := actualBookAngleClockParameters (n:=n) U hU b c hc y
      e y=(ψ (d q.1,q.2):M))
    (A : Set E) (W T : Set ℝ)
    (hA : A⊆bookActualPrincipalBaseDomain (n:=n) U b)
    (hW : W⊆Ioo 0 1) (hT : T⊆Ioo (-c) c) :
    e '' (bookAmbientAngleClockCoordinates n ⁻¹' ((A×ˢW)×ˢT)) =
      (fun q : X => (ψ (d q.1,q.2):M)) ''
        {q : X | (q.1.1:B)∈(chartAt E b).symm '' A ∧ (q.1.2:ℝ)∈W ∧ (q.2:ℝ)∈T} := by
  let p := actualBookAngleClockParameters (n:=n) U hU b c hc
  let g : X→M := fun q => (ψ (d q.1,q.2):M)
  let l := bookAmbientAngleClockCoordinates n
  let R : Set V := l ⁻¹' ((A×ˢW)×ˢT)
  have hR : R⊆e.source := by
    rw [hs,actual_book_angle_clock_parameter_source]
    intro x hx
    exact ⟨⟨hA hx.1.1,hW hx.1.2⟩,hT hx.2⟩
  have hE : EqOn e (g∘p) R := fun x hx => hChart x (hR hx)
  change e '' R=g '' _
  rw [hE.image_eq]
  change (fun x => g (p x)) '' R=g '' _
  rw [←image_image,actual_book_angle_clock_parameter_rectangle_image
    (n:=n) U hU b c hc A W T hA hW hT]

/-- For the full principal turn the actual ambient chart
image is precisely the original piece over the requested base
coordinate subset with the cut section deleted. -/
theorem actual_book_ambient_full_angle_rectangle_image
    (hc : 0<c) (hU : Nonempty U) (b : B)
    (π : Z→B) (d : Diffeomorph IP IZ (U×actualBookOpenTurn) D ∞)
    (hπ : ∀ q : U×actualBookOpenTurn, π (d q:Z)=(q.1:B))
    (ψ : Diffeomorph IT IV (Z×J) O ∞)
    (e : OpenPartialHomeomorph V M)
    (hs : e.source=(actualBookAngleClockParameters (n:=n) U hU b c hc).source)
    (hChart : ∀ y∈e.source, let q := actualBookAngleClockParameters (n:=n) U hU b c hc y
      e y=(ψ (d q.1,q.2):M))
    (A : Set E) (T : Set ℝ) (hA : A⊆bookActualPrincipalBaseDomain (n:=n) U b) (hT : T⊆Ioo (-c) c) :
    e '' (bookAmbientAngleClockCoordinates n ⁻¹' ((A×ˢIoo 0 1)×ˢT)) =
      (fun q : Z×J => (ψ q:M)) ''
        {q : Z×J | π q.1∈(chartAt E b).symm '' A ∧ q.1∈D ∧ (q.2:ℝ)∈T} := by
  rw [actual_book_ambient_angle_chart_rectangle_image hc hU b d ψ e hs hChart A (Ioo 0 1) T hA
    (Subset.refl _) hT]
  ext m
  constructor
  · rintro ⟨q,hq,rfl⟩
    have hp : π (d q.1:Z)∈(chartAt E b).symm '' A := by
      rw [hπ]
      exact hq.1
    exact ⟨((d q.1:Z),q.2),⟨hp,(d q.1).2,hq.2.2⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    let v := d.symm ⟨z.1,hz.2.1⟩
    let q : X := (v,z.2)
    have hv : d v=⟨z.1,hz.2.1⟩ := d.apply_symm_apply _
    have hvZ : (d v:Z)=z.1 := congrArg Subtype.val hv
    have hπv : (v.1:B)=π z.1 := (hπ v).symm.trans (congrArg π hvZ)
    have hqB : (v.1:B)∈(chartAt E b).symm '' A := hπv.symm ▸ hz.1
    refine ⟨q,⟨hqB,v.2.2,hz.2.2⟩,?_⟩
    change (ψ (d v,z.2):M)=(ψ z:M)
    rw [hvZ]

#print axioms actual_book_ambient_angle_chart_rectangle_image
#print axioms actual_book_ambient_full_angle_rectangle_image
end CannasHarness.Smooth.Ch30BookCircle
