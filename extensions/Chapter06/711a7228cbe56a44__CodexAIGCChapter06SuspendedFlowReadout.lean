import CannasHarness.CodexAIGCChapter06UniformSmoothFlow

/-!
# Actual non-autonomous isotopy from the autonomous clock suspension

The first coordinate of the complete (b(t),W(t,x)) flow is computed
by a scalar autonomous equation. It is the same for all initial x
with the same initial clock and equals real time where b=1 along
the chosen time interval. The original time slice therefore gives
a true smooth diffeomorphism of M, with its inverse from the reverse
full flow. This proof assumes the complete product flow as actual
data, not existence of a time-dependent isotopy or a matching inverse.
-/

set_option autoImplicit false

noncomputable section

open Set Function
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch06SuspendedFlowReadout

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,ℝ × E)
local notation "IT" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E))

local instance chartedProd : ChartedSpace (ℝ × E) (ℝ × M) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ × M)
  infer_instance

/-- The true autonomous suspension on the product carrier, including
an optional compact-time cutoff in both entries. -/
def suspended (b : ℝ → ℝ) (W : ℝ → (x : M) → TangentSpace IE x)
    (z : ℝ × M) : TangentSpace IP z :=
  (b z.1,(show E from W z.1 z.2))

private theorem first_smooth :
    ContMDiff IP IR ∞ (@Prod.fst ℝ M) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst

private theorem second_smooth :
    ContMDiff IP IE ∞ (@Prod.snd ℝ M) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

/-- Autonomous time readout on the real line from each actual
original product-space trajectory. -/
theorem fst_curve (b : ℝ → ℝ) (W : ℝ → (x : M) → TangentSpace IE x)
    {γ : ℝ → ℝ × M}
    (hγ : IsMIntegralCurve (I := IP) γ (suspended b W)) :
    IsMIntegralCurve (I := IR) (fun s ↦ (γ s).1) b := by
  intro t
  have hFst : HasMFDerivAt IP IR (@Prod.fst ℝ M) (γ t)
      (ContinuousLinearMap.fst ℝ ℝ E) := by
    rw [modelWithCornersSelf_prod]
    exact hasMFDerivAt_fst (γ t)
  have h := hFst.comp t (hγ t)
  apply h.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro s
  rfl

/-- The manifold derivative of the true second projection reads out
precisely W evaluated at the actual first coordinate and point. -/
theorem snd_curve_velocity (b : ℝ → ℝ) (W : ℝ → (x : M) → TangentSpace IE x)
    {γ : ℝ → ℝ × M}
    (hγ : IsMIntegralCurve (I := IP) γ (suspended b W)) (t : ℝ) :
    mfderiv IR IE (fun s ↦ (γ s).2) t (1 : ℝ) = W (γ t).1 (γ t).2 := by
  have hSnd : HasMFDerivAt IP IE (@Prod.snd ℝ M) (γ t)
      (ContinuousLinearMap.snd ℝ ℝ E) := by
    rw [modelWithCornersSelf_prod]
    exact hasMFDerivAt_snd (γ t)
  have h := (hSnd.comp t (hγ t)).mfderiv
  have hp := congrArg (fun A : ℝ →L[ℝ] E ↦ A 1) h
  change mfderiv IR IE (fun s ↦ (γ s).2) t (1 : ℝ) =
    (1 : ℝ) • W (γ t).1 (γ t).2 at hp
  simpa only [one_smul] using hp

private theorem fixedTimeInclusion_smooth (c : ℝ) :
    ContMDiff IE IP ∞ (fun x : M ↦ (c,x)) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_const.prodMk contMDiff_id

private theorem graph_real_smooth {g : M → ℝ} (hg : ContMDiff IE IR ∞ g) :
    ContMDiff IE IP ∞ (fun x : M ↦ (g x,x)) := by
  rw [modelWithCornersSelf_prod]
  exact hg.prodMk contMDiff_id

/-- Any actual smooth group of product diffeomorphisms whose first
coordinate is independent of the spatial starting point induces a
genuine smooth all-real isotopy of the same individual manifold. -/
theorem project_isotopy (Φ : Isotopy (ℝ × E) (ℝ × M))
    (hGrp : ∀ s t : ℝ, ∀ z : ℝ × M, Φ.atTime (s+t) z = Φ.atTime s (Φ.atTime t z))
    (hClock : ∀ t u : ℝ, ∀ x y : M, (Φ.atTime t (u,x)).1 = (Φ.atTime t (u,y)).1) :
    ∃ ρ : Isotopy E M, ∀ t : ℝ, ∀ x : M, ρ.atTime t x = (Φ.atTime t (0,x)).2 := by
  let F (t : ℝ) (x : M) := (Φ.atTime t (0,x)).2
  let G (t : ℝ) (x : M) := (Φ.atTime (-t) ((Φ.atTime t (0,x)).1,x)).2
  have hInv (t : ℝ) (z : ℝ × M) : Φ.atTime (-t) (Φ.atTime t z) = z := by
    rw [← hGrp,neg_add_cancel,Φ.starts]
  have hInv' (t : ℝ) (z : ℝ × M) : Φ.atTime t (Φ.atTime (-t) z) = z := by
    rw [← hGrp,add_neg_cancel,Φ.starts]
  have hGF (t : ℝ) (x : M) : G t (F t x) = x := by
    have h := hClock t 0 (F t x) x
    change (Φ.atTime (-t) ((Φ.atTime t (0,F t x)).1,F t x)).2 = x
    rw [h]
    exact congrArg Prod.snd (hInv t (0,x))
  have hFG (t : ℝ) (x : M) : F t (G t x) = x := by
    let q := Φ.atTime t (0,x)
    let z := Φ.atTime (-t) (q.1,x)
    have hz : z.1 = 0 :=
      (hClock (-t) q.1 x q.2).trans (congrArg Prod.fst (hInv t (0,x)))
    have hz' : (0,G t x) = z := Prod.ext hz.symm rfl
    change (Φ.atTime t (0,G t x)).2 = x
    rw [hz']
    exact congrArg Prod.snd (hInv' t (q.1,x))
  have fSmooth (t : ℝ) : ContMDiff IE IE ∞ (F t) :=
    second_smooth.comp ((Φ.atTime t).contMDiff.comp (fixedTimeInclusion_smooth 0))
  have gSmooth (t : ℝ) : ContMDiff IE IE ∞ (G t) := by
    have hClockS : ContMDiff IE IR ∞ (fun x : M ↦ (Φ.atTime t (0,x)).1) :=
      first_smooth.comp ((Φ.atTime t).contMDiff.comp (fixedTimeInclusion_smooth 0))
    have hJ := graph_real_smooth hClockS
    exact second_smooth.comp ((Φ.atTime (-t)).contMDiff.comp hJ)
  let φ (t : ℝ) : M ≃ₘ⟮IE,IE⟯ M :=
    { toEquiv := ⟨F t,G t,hGF t,hFG t⟩
      contMDiff_toFun := fSmooth t
      contMDiff_invFun := gSmooth t }
  have hStart (x : M) : φ 0 x = x := congrArg Prod.snd (Φ.starts (0,x))
  let J : M × ℝ → (ℝ × M) × ℝ := fun z ↦ ((0,z.1),z.2)
  have hJ : ContMDiff (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,ℝ))
      (ModelWithCorners.prod 𝓘(ℝ,ℝ × E) 𝓘(ℝ,ℝ)) ∞ J :=
    ((fixedTimeInclusion_smooth 0).comp contMDiff_fst).prodMk contMDiff_snd
  let ρ : Isotopy E M := ⟨φ,hStart,second_smooth.comp (Φ.smooth.comp hJ)⟩
  exact ⟨ρ,fun _ _ ↦ rfl⟩

/-- True time-dependent ODE after projecting a complete suspended
flow. The clock cutoff equals one on the designated open interval
containing zero; on that interval the scalar flow equals the very
same real parameter, not merely a monotone reparametrization. -/
theorem timeDependentIsotopy_of_suspendedFlow
    (b : ℝ → ℝ) (W : ℝ → (x : M) → TangentSpace IE x)
    (hbSmooth : ContMDiff IR 𝓘(ℝ,ℝ).tangent 1 (fun u ↦ (⟨u,b u⟩ : TangentBundle IR ℝ)))
    {l r : ℝ} (h0 : (0 : ℝ) ∈ Ioo l r) (hb : ∀ t ∈ Ioo l r, b t = 1)
    (Φ : Isotopy (ℝ × E) (ℝ × M))
    (hGrp : ∀ s t : ℝ, ∀ z : ℝ × M, Φ.atTime (s+t) z = Φ.atTime s (Φ.atTime t z))
    (hΦ : ∀ z : ℝ × M, IsMIntegralCurve (I := IP) (fun t ↦ Φ.atTime t z) (suspended b W)) :
    ∃ ρ : Isotopy E M, ∀ t ∈ Ioo l r, ∀ x : M,
      mfderiv IR IE (fun s : ℝ ↦ ρ.atTime s x) t (1 : ℝ) = W t (ρ.atTime t x) := by
  have hFirst (u : ℝ) (x : M) :
      IsMIntegralCurve (I := IR) (fun t ↦ (Φ.atTime t (u,x)).1) b :=
    fst_curve b W (hΦ (u,x))
  have hClock (t u : ℝ) (x y : M) : (Φ.atTime t (u,x)).1 = (Φ.atTime t (u,y)).1 := by
    have hi : (Φ.atTime 0 (u,x)).1 = (Φ.atTime 0 (u,y)).1 := by rw [Φ.starts,Φ.starts]
    exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      hbSmooth (hFirst u x) (hFirst u y) hi) t
  have hId : IsMIntegralCurveOn (I := IR) (id : ℝ → ℝ) b (Ioo l r) := by
    intro t ht
    have h := (hasMFDerivAt_id (I := IR) (x := t)).hasMFDerivWithinAt (s := Ioo l r)
    apply h.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro s
    change (show ℝ from s) = (show ℝ from s) * b t
    rw [hb t ht,mul_one]
  have hReal (t : ℝ) (ht : t ∈ Ioo l r) (x : M) : (Φ.atTime t (0,x)).1 = t :=
    isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0 hbSmooth
      ((hFirst 0 x).isMIntegralCurveOn (Ioo l r)) hId (congrArg Prod.fst (Φ.starts (0,x))) ht
  obtain ⟨ρ,hρ⟩ := project_isotopy Φ hGrp hClock
  refine ⟨ρ,?_⟩
  intro t ht x
  have he : (fun s : ℝ ↦ ρ.atTime s x) = (fun s : ℝ ↦ (Φ.atTime s (0,x)).2) :=
    funext fun s ↦ hρ s x
  rw [he]
  have hu : mfderiv IR IE (fun s : ℝ ↦ (Φ.atTime s (0,x)).2) t (1 : ℝ) =
      W (Φ.atTime t (0,x)).1 (Φ.atTime t (0,x)).2 :=
    snd_curve_velocity b W (hΦ (0,x)) t
  rw [hReal t ht x] at hu
  exact hu.trans (congrArg (W t) (hρ t x).symm)

end CannasHarness.Smooth.Ch06SuspendedFlowReadout
