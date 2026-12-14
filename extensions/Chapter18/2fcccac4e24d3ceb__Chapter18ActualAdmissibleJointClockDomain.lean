import CannasHarness.Chapter18ActualAdmissibleHamiltonianClock
import CannasHarness.Chapter18ActualCompactBandJointEndpoint

/-! Recursive exact domain of a finite ordered composition of the
original clocks. On this domain the jointly varying time map is a
genuine smooth local map. Its elementary joint derivative has both
the actual time-vector and the actual fixed-time tangent map. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular
open Ch06ActualTimeFlow

def orderedNativeClocks_admissible {M : Type} :
    (k : ℕ) → (Fin k→ℝ→M→M) → (Fin k→Set (ℝ×M)) → (Fin k→ℝ) → M → Prop
  | 0, _, _, _, _ => True
  | k+1, G,D,t,p =>
    let g := fun i : Fin k => G i.succ
    let d := fun i : Fin k => D i.succ
    let s := fun i : Fin k => t i.succ
    orderedNativeClocks_admissible k g d s p ∧
      (t 0,orderedNativeClocks g s p)∈D 0

theorem orderedNativeClocks_zero_admissible {M : Type} {k : ℕ}
    (G : Fin k→ℝ→M→M) (D : Fin k→Set (ℝ×M)) (p : M)
    (hZ : ∀ i x, G i 0 x=x) (hD : ∀ i x, (0,x)∈D i) :
    orderedNativeClocks_admissible k G D 0 p ∧ orderedNativeClocks G 0 p=p := by
  induction k with
  | zero => exact ⟨trivial,rfl⟩
  | succ k ih =>
    let g := fun i : Fin k => G i.succ
    let d := fun i : Fin k => D i.succ
    have hI := ih g d (fun i => hZ i.succ) (fun i => hD i.succ)
    change (orderedNativeClocks_admissible k g d 0 p ∧
      ((0:ℝ),orderedNativeClocks g 0 p)∈D 0) ∧
      G 0 0 (orderedNativeClocks g 0 p)=p
    rw [hI.2,hZ]
    exact ⟨⟨hI.1,hD 0 p⟩,rfl⟩

theorem orderedNativeClocks_invariant_at_admissible {M V : Type} {k : ℕ}
    (G : Fin k→ℝ→M→M) (D : Fin k→Set (ℝ×M)) (f : M→V)
    (hG : ∀ i t p, (t,p)∈D i → f (G i t p)=f p)
    (t : Fin k→ℝ) (p : M) (hp : orderedNativeClocks_admissible k G D t p) :
    f (orderedNativeClocks G t p)=f p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let g := fun i : Fin k => G i.succ
    let d := fun i : Fin k => D i.succ
    let v := fun i : Fin k => t i.succ
    let q := orderedNativeClocks g v p
    have hTail : orderedNativeClocks_admissible k g d v p := hp.1
    have hHead : (t 0,q)∈D 0 := hp.2
    exact (hG 0 (t 0) q hHead).trans (ih g d (fun i => hG i.succ) v hTail)

section localSmoothness
variable {E M F X B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]
  [TopologicalSpace B] [ChartedSpace B X]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem orderedNativeClocks_actual_smooth_near (IX : ModelWithCorners ℝ F B) {k : ℕ}
    (G : Fin k→ℝ→M→M) (D : Fin k→Set (ℝ×M))
    (hO : ∀ i, IsOpen (D i))
    (hG : ∀ i, ContMDiffOn (ModelWithCorners.prod IR IM) IM ∞
      (fun z : ℝ×M => G i z.1 z.2) (D i))
    (s : X→Fin k→ℝ) (p : X→M) (x : X)
    (hs : ∀ i, ContMDiffAt IX IR ∞ (fun z => s z i) x)
    (hp : ContMDiffAt IX IM ∞ p x)
    (hx : orderedNativeClocks_admissible k G D (s x) (p x)) :
    ContMDiffAt IX IM ∞ (fun z => orderedNativeClocks G (s z) (p z)) x ∧
      ∀ᶠ z in 𝓝 x, orderedNativeClocks_admissible k G D (s z) (p z) := by
  induction k with
  | zero => exact ⟨hp,Filter.Eventually.of_forall (fun _ => trivial)⟩
  | succ k ih =>
    let g := fun i : Fin k => G i.succ
    let d := fun i : Fin k => D i.succ
    let v : X→Fin k→ℝ := fun z i => s z i.succ
    let q : X→M := fun z => orderedNativeClocks g (v z) (p z)
    have hTail : orderedNativeClocks_admissible k g d (v x) (p x) := hx.1
    have hR := ih g d (fun i => hO i.succ) (fun i => hG i.succ) v
      (fun i => hs i.succ) hTail
    let pair : X→ℝ×M := fun z => (s z 0,q z)
    have hP : ContMDiffAt IX (ModelWithCorners.prod IR IM) ∞ pair x := (hs 0).prodMk hR.1
    have hD : pair x∈D 0 := hx.2
    have h0 := (hG 0 (pair x) hD).contMDiffAt ((hO 0).mem_nhds hD)
    refine ⟨h0.comp x hP,?_⟩
    have hMem : ∀ᶠ z in 𝓝 x, pair z∈D 0 :=
      hP.continuousAt.preimage_mem_nhds ((hO 0).mem_nhds hD)
    filter_upwards [hR.2,hMem] with z hz hz'
    exact ⟨hz,hz'⟩
end localSmoothness

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

def actualAmbientJointEndpointAdmissible (t : Fin n→ℝ) (p : M) : Prop :=
  orderedNativeClocks_admissible n H.clock H.domainSet t p

theorem actualAmbientJointEndpointAdmissible_zero (p : M) :
    H.actualAmbientJointEndpointAdmissible 0 p ∧ H.actualAmbientJointEndpoint 0 p=p :=
  orderedNativeClocks_zero_admissible H.clock H.domainSet p H.clock_zero (fun i x =>
    (actualMaximalTimeDomain_initial (H.stationary_smooth i) 0 x).1)

theorem actualAmbientJointEndpoint_integral_at_admissible
    {t : Fin n→ℝ} {p : M} (h : H.actualAmbientJointEndpointAdmissible t p) :
    actualJointIntegralMap H.f (H.actualAmbientJointEndpoint t p)=actualJointIntegralMap H.f p :=
  orderedNativeClocks_invariant_at_admissible H.clock H.domainSet (actualJointIntegralMap H.f)
    (fun i _ x hx => funext (fun j => H.clock_integral i j x hx)) t p h

/-- Joint derivative of one physical clock, evaluated along its
actual admissible time/initial condition. -/
theorem clock_hasMFDerivAt_joint_admissible (i : Fin n) {t : ℝ} {p : M}
    (ht : t∈H.domain i p) :
    HasMFDerivAt (ModelWithCorners.prod IR IM) IM
      (fun z : ℝ×M => H.clock i z.1 z.2) (t,p)
      ((timeLine (D:=E) ((H.field i).atPoint (H.clock i t p))).comp
          (ContinuousLinearMap.fst ℝ ℝ E) +
        (show E→L[ℝ]E from mfderiv IM IM (H.clock i t) p).comp
          (ContinuousLinearMap.snd ℝ ℝ E)) := by
  let I := ModelWithCorners.prod IR IM
  let Φ : ℝ×M→M := fun z => H.clock i z.1 z.2
  let D : (ℝ×E)→L[ℝ]E := mfderiv I IM Φ (t,p)
  have hAt := ((H.clock_open_smooth i).2 (t,p) ht).contMDiffAt
    ((H.clock_open_smooth i).1.mem_nhds ht)
  have hD : HasMFDerivAt I IM Φ (t,p) D :=
    (hAt.mdifferentiableAt (by simp)).hasMFDerivAt
  let Lt : ℝ→L[ℝ](ℝ×E) :=
    (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ→L[ℝ]E)
  let Lp : E→L[ℝ](ℝ×E) :=
    (0 : E→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ E)
  have htIncl : HasMFDerivAt IR I (fun r : ℝ => (r,p)) t Lt :=
    (hasMFDerivAt_id (I:=IR) t).prodMk (hasMFDerivAt_const (I:=IR) (I':=IM) p t)
  have hpIncl : HasMFDerivAt IM I (fun x : M => (t,x)) p Lp :=
    (hasMFDerivAt_const (I:=IM) (I':=IR) t p).prodMk (hasMFDerivAt_id (I:=IM) p)
  have htD := hD.comp t htIncl
  have hpD := hD.comp p hpIncl
  let X : E := (H.field i).atPoint (H.clock i t p)
  let L : E→L[ℝ]E := mfderiv IM IM (H.clock i t) p
  have hT : D.comp Lt=timeLine (D:=E) X := htD.mfderiv.symm.trans (H.clock_ode i p ht).mfderiv
  have hP : D.comp Lp=L := hpD.mfderiv.symm
  apply hD.congr_mfderiv
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  change D (u,v) = timeLine (D:=E) X u + L v
  have hDe : (u,v)=Lt u+Lp v := by ext <;> simp [Lt,Lp]
  have hT' : D (Lt u)=timeLine (D:=E) X u := DFunLike.congr_fun hT u
  have hP' : D (Lp v)=L v := DFunLike.congr_fun hP v
  rw [hDe,map_add,hT',hP']

end ActualJointHamiltonianData

#print axioms orderedNativeClocks_actual_smooth_near
#print axioms ActualJointHamiltonianData.actualAmbientJointEndpoint_integral_at_admissible
#print axioms ActualJointHamiltonianData.clock_hasMFDerivAt_joint_admissible
end CannasHarness.Smooth.Ch18JointRegular
