import CannasHarness.Chapter30ActualVectorSuspensionMomentField
import CannasHarness.Chapter30ActualCircleMoserCompleteClock

/-! Actual globally complete smooth equivariant suspension, true
global vector moment preservation, and exact translation in the
artificial clock on the genuine plateau. No guessed trajectories
are used to identify the actual flow. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling Ch27NativeCompactFlow

section Projections
variable {I F Z : Type*} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] {r : ℝ}
local notation "Y" => I→ℝ
local notation "VA" => actualNativeVectorDomainBall Y r
local notation "N" => Z×VA
local notation "L" => N×ℝ
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "IK" => ModelWithCorners.prod IH IR
local notation "IP" => 𝓘(ℝ,(F×Y)×ℝ)

def actualNativeVectorMoserSpacetimeMoment (q : L) : Y := (q.1.2:Y)

theorem actual_native_vector_moser_spacetime_moment_smooth :
    ContMDiff IP IY ∞ (actualNativeVectorMoserSpacetimeMoment (r:=r) (Z:=Z) (I:=I)) := by
  have h : ContMDiff IH IY ∞ (fun p : N => (p.2:Y)) := by
    rw [modelWithCornersSelf_prod]; exact contMDiff_subtype_val.comp contMDiff_snd
  rw [modelWithCornersSelf_prod]
  exact h.comp contMDiff_fst

theorem actual_native_vector_moser_spacetime_moment_jet (q : L) (u : (F×Y)×ℝ) :
    let D : ((F×Y)×ℝ)→L[ℝ]Y := mfderiv IP IY actualNativeVectorMoserSpacetimeMoment q
    D u=u.1.2 := by
  let x : N→Y := fun p => (p.2:Y)
  let X : (F×Y)→L[ℝ]Y := mfderiv IH IY x q.1
  let P : ((F×Y)×ℝ)→L[ℝ](F×Y) := mfderiv IK IH (Prod.fst : L→N) q
  let D : ((F×Y)×ℝ)→L[ℝ]Y := mfderiv IP IY actualNativeVectorMoserSpacetimeMoment q
  have hx : ContMDiff IH IY ∞ x := by
    rw [modelWithCornersSelf_prod]; exact contMDiff_subtype_val.comp contMDiff_snd
  have hD : D=X.comp P := by
    change (show ((F×Y)×ℝ)→L[ℝ]Y from mfderiv IP IY (x ∘ (Prod.fst : L→N)) q)=_
    rw [modelWithCornersSelf_prod]
    exact mfderiv_comp q (hx.mdifferentiableAt (by simp)) mdifferentiableAt_fst
  have hP : P=ContinuousLinearMap.fst ℝ (F×Y) ℝ := mfderiv_fst
  have hX : X=ContinuousLinearMap.snd ℝ F Y := by
    change (show (F×Y)→L[ℝ]Y from mfderiv IH IY x q.1)=_
    rw [modelWithCornersSelf_prod]
    exact actual_vector_band_clock_mfderiv VA q.1
  change D u=u.1.2
  rw [hD,hP,hX]
  rfl

theorem actual_native_vector_moser_spacetime_clock_smooth :
    ContMDiff IP IR ∞ (Prod.snd : L→ℝ) := by rw [modelWithCornersSelf_prod]; exact contMDiff_snd

theorem actual_native_vector_moser_spacetime_clock_jet (q : L) (u : (F×Y)×ℝ) :
    (show ℝ from mfderiv IP IR (Prod.snd : L→ℝ) q u)=u.2 := by
  rw [modelWithCornersSelf_prod,mfderiv_snd]
  rfl
end Projections

section Flow
variable {I F Z D G : Type*} [Fintype I]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  {r δ : ℝ}
local notation "Y" => I→ℝ
local notation "VA" => actualNativeVectorDomainBall Y r
local notation "N" => Z×VA
local notation "L" => N×ℝ
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IP" => 𝓘(ℝ,(F×Y)×ℝ)
local notation "IQ" => ModelWithCorners.prod IP IR

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ F] [CompleteSpace F] in
private theorem actual_native_vector_suspension_projected_deriv
    (V : SmoothVectorField ((F×Y)×ℝ) L) (Φ : ActualNativeCompleteFlow V)
    (x : L→W) (hx : ContMDiff IP 𝓘(ℝ,W) ∞ x) (q : L) (s : ℝ) :
    HasDerivAt (fun t => x (Φ.eval (q,t)))
      (show W from mfderiv IP 𝓘(ℝ,W) x (Φ.eval (q,s)) (V.atPoint (Φ.eval (q,s)))) s := by
  let p := Φ.eval (q,s)
  let A : ((F×Y)×ℝ)→L[ℝ]W := mfderiv IP 𝓘(ℝ,W) x p
  let M : (F×Y)×ℝ := V.atPoint p
  have hd := ((hx.mdifferentiableAt (by simp)).hasMFDerivAt.comp s (Φ.derivative q s)).hasFDerivAt
  have he : A.comp ((1 : ℝ→L[ℝ]ℝ).smulRight M)=(1 : ℝ→L[ℝ]ℝ).smulRight (A M) := by
    apply ContinuousLinearMap.ext
    intro t
    change A (t • M)=t • A M
    rw [map_smul]
  have hD : HasFDerivAt (fun t => x (Φ.eval (q,t))) ((1 : ℝ→L[ℝ]ℝ).smulRight (A M)) s := he ▸ hd
  have h := hD.hasDerivAt
  change HasDerivAt (fun t => x (Φ.eval (q,t))) ((1:ℝ) • A M) s at h
  change HasDerivAt (fun t => x (Φ.eval (q,t))) (A M) s
  simpa only [one_smul] using h

variable {φ : SmoothAction D G F Z}
  {σ Ω : Form (F×(I→ℝ)) (Z×actualNativeVectorDomainBall (I→ℝ) r) 2}
  {P : Form (F×(I→ℝ)) (Z×actualNativeVectorDomainBall (I→ℝ) r) 1}
  {t₀ : actualNativeVectorDomainBall (I→ℝ) r} {X : I→D}

theorem actual_native_vector_moser_complete_flow_preserves_moment
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ)
    (Φ : ActualNativeCompleteFlow (actualNativeVectorMoserSuspension h)) (q : L) (s : ℝ) :
    ((Φ.eval (q,s)).1.2:Y)=(q.1.2:Y) := by
  let V := actualNativeVectorMoserSuspension h
  let x : L→Y := actualNativeVectorMoserSpacetimeMoment
  let f := fun t => x (Φ.eval (q,t))
  have hD (t : ℝ) : HasDerivAt f 0 t := by
    have hF := actual_native_vector_suspension_projected_deriv V Φ x actual_native_vector_moser_spacetime_moment_smooth q t
    let p := Φ.eval (q,t)
    have he : (show Y from mfderiv IP IY x p (V.atPoint p))=0 :=
      (actual_native_vector_moser_spacetime_moment_jet p (V.atPoint p)).trans
        (actual_native_vector_moser_suspension_zero_moment h p)
    exact he ▸ hF
  have hf : f s=f 0 := is_const_of_deriv_eq_zero
    (fun t => (hD t).differentiableAt) (fun t => (hD t).deriv) s 0
  exact hf.trans (congrArg x (Φ.zero q))

theorem actual_native_vector_moser_complete_flow_clock_ode
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ)
    (Φ : ActualNativeCompleteFlow (actualNativeVectorMoserSuspension h))
    (q : L) (hq : ‖(q.1.2:Y)‖≤δ/4) :
    IsMIntegralCurve (I:=IR) (fun t => (Φ.eval (q,t)).2) actualNativeCircleMoserScalarClock.atPoint := by
  intro t
  let V := actualNativeVectorMoserSuspension h
  let p := Φ.eval (q,t)
  have hp : ‖(p.1.2:Y)‖≤δ/4 := by
    rw [actual_native_vector_moser_complete_flow_preserves_moment h Φ q t]
    exact hq
  have hs : (p.1.2:Y)∈closedBall 0 (actualNativeVectorMoserMomentBump (I:=I) h.radius_pos).rIn := by
    change dist ((p.1.2:Y)) 0≤δ/4
    rwa [dist_zero_right]
  have hw : actualNativeVectorMoserWeight h.radius_pos p=actualNativeCircleMoserClockBump p.2 := by
    rw [actualNativeVectorMoserWeight,(actualNativeVectorMoserMomentBump (I:=I) h.radius_pos).one_of_mem_closedBall hs,one_mul]
  have hD := actual_native_vector_suspension_projected_deriv V Φ Prod.snd actual_native_vector_moser_spacetime_clock_smooth q t
  have hE : (show ℝ from mfderiv IP IR (Prod.snd : L→ℝ) p (V.atPoint p))=
      actualNativeCircleMoserScalarClock.atPoint p.2 :=
    (actual_native_vector_moser_spacetime_clock_jet p (V.atPoint p)).trans
      ((actual_native_vector_moser_suspension_clock_value h p).trans hw)
  change HasDerivAt (fun t => (Φ.eval (q,t)).2)
    (show ℝ from mfderiv IP IR (Prod.snd : L→ℝ) p (V.atPoint p)) t at hD
  rw [hE] at hD
  exact hD.hasFDerivAt.hasMFDerivAt

/-- The actual generated clock is exactly physical elapsed time on
the signed buffer, by actual native uniqueness against the true
affine scalar comparison; no actual trajectory stays premise. -/
theorem actual_native_vector_moser_complete_flow_clock_translation
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ)
    (Φ : ActualNativeCompleteFlow (actualNativeVectorMoserSuspension h))
    (q : L) (hq : ‖(q.1.2:Y)‖≤δ/4) (hqT : q.2∈Ioo (-1/4:ℝ) (5/4))
    (s : ℝ) (hs : q.2+s∈Ioo (-1/4:ℝ) (5/4)) :
    (Φ.eval (q,s)).2=q.2+s := by
  let a := -1/4-q.2
  let b := 5/4-q.2
  let ℓ := fun t : ℝ => q.2+t
  have hℓ : IsMIntegralCurveOn (I:=IR) ℓ actualNativeCircleMoserScalarClock.atPoint (Ioo a b) := by
    intro t ht
    have hPlateau : ℓ t∈closedBall (1/2:ℝ) actualNativeCircleMoserClockBump.rIn := by
      change dist (q.2+t) (1/2)≤3/4
      rw [Real.dist_eq,abs_le]
      have hlo : -1/4-q.2<t := ht.1
      have hhi : t<5/4-q.2 := ht.2
      exact ⟨by linarith,by linarith⟩
    have hX : (show ℝ from actualNativeCircleMoserScalarClock.atPoint (ℓ t))=1 :=
      actualNativeCircleMoserClockBump.one_of_mem_closedBall hPlateau
    have hD : HasFDerivAt ℓ (ContinuousLinearMap.id ℝ ℝ) t :=
      (hasFDerivAt_id t).const_add q.2
    have hi : (1 : ℝ→L[ℝ]ℝ).smulRight (1:ℝ)=ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro u
      change u*1=u
      exact mul_one u
    have he : (1 : ℝ→L[ℝ]ℝ).smulRight
        (show ℝ from actualNativeCircleMoserScalarClock.atPoint (ℓ t))=ContinuousLinearMap.id ℝ ℝ :=
      (congrArg (fun z : ℝ => (1 : ℝ→L[ℝ]ℝ).smulRight z) hX).trans hi
    exact he.symm ▸ hD.hasMFDerivAt.hasMFDerivWithinAt
  have hODE := (actual_native_vector_moser_complete_flow_clock_ode h Φ q hq).isMIntegralCurveOn (Ioo a b)
  have hZ : (Φ.eval (q,0)).2=ℓ 0 := by rw [Φ.zero]; simp [ℓ]
  have h0 : (0:ℝ)∈Ioo a b := ⟨by dsimp [a]; linarith [hqT.1],by dsimp [b]; linarith [hqT.2]⟩
  exact actual_native_flow_eq_on_interval actualNativeCircleMoserScalarClock
    (fun t => (Φ.eval (q,t)).2) ℓ a b 0 h0 hODE hℓ hZ
    ⟨by dsimp [a]; linarith [hs.1],by dsimp [b]; linarith [hs.2]⟩

variable [CompactSpace Z] [T2Space Z]

/-- Genuine jointly native smooth complete equivariant autonomous
flow, not a model or postulated bounded solution. -/
theorem exists_actual_vector_moser_suspension_complete_equivariant_flow
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ) :
    let V := actualNativeVectorMoserSuspension h
    let ψ := actualNativeVectorMoserSuspendedAction (I:=I) (r:=r) φ
    ∃ Φ : ActualNativeCompleteFlow V, ContMDiff IQ IP ∞ Φ.eval ∧
      ∀ g q s, Φ.eval (ψ.action g q,s)=ψ.action g (Φ.eval (q,s)) := by
  let V := actualNativeVectorMoserSuspension h
  let ψ := actualNativeVectorMoserSuspendedAction (I:=I) (r:=r) φ
  obtain ⟨Φ,hS⟩ := actual_native_smooth_compactly_supported_complete_flow V
    (actual_native_vector_moser_suspension_compact h)
  exact ⟨Φ,hS,fun g q s => actual_native_complete_flow_equivariant ψ V Φ
    (actual_native_vector_moser_suspension_equivariant h) g q s⟩
end Flow

#print axioms actual_native_vector_moser_spacetime_moment_jet
#print axioms actual_native_vector_moser_spacetime_clock_jet
#print axioms actual_native_vector_moser_complete_flow_preserves_moment
#print axioms actual_native_vector_moser_complete_flow_clock_ode
#print axioms actual_native_vector_moser_complete_flow_clock_translation
#print axioms exists_actual_vector_moser_suspension_complete_equivariant_flow
end CannasHarness.Smooth.Ch30BookCircle
