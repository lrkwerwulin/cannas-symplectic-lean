import CannasHarness.CodexAIGCChapter30NativeMoserCompactTime

/-! Continuous evolution on the full closed Moser comparison interval. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Function Module ContinuousAlternatingMap
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeConnectionComparison

namespace CannasHarness.Smooth.Ch30NativeMoser

/-- Actual start and evaluation times range over the closed comparison interval.
Each curve will still solve the ODE on an open real interval. -/
abbrev NativeMoserComparisonTime := Set.Icc (0:ℝ) 1

local notation "T" => NativeMoserComparisonTime

section General

variable {H M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold 𝓘(ℝ,H) ∞ M] [FiniteDimensional ℝ H] [T2Space M]

/-- A family of genuine comparison curves, without continuity in the
initial data built into the hypothesis. -/
structure NativeMoserComparisonCurves (A B : Form H M 2) (η : Form H M 1) where
  eval : (T × M) × T → M
  initial : ∀ q : T × M, eval (q,q.1) = q.2
  realizes : ∀ q : T × M, ∃ (J : Set ℝ) (ζ : ℝ → M),
    IsOpen J ∧ IsPreconnected J ∧ Set.Icc (0:ℝ) 1 ⊆ J ∧
      NativeMoserSolvedOn A B η ζ J ∧ ∀ u : T, ζ u.val = eval (q,u)

namespace NativeMoserComparisonCurves

variable {A B : Form H M 2} {η : Form H M 1}

private theorem equal_on_overlap (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    {J K : Set ℝ} {ζ ξ : ℝ → M} (hJo : IsOpen J) (hKo : IsOpen K)
    (hJc : IsPreconnected J) (hKc : IsPreconnected K)
    (hζ : NativeMoserSolvedOn A B η ζ J) (hξ : NativeMoserSolvedOn A B η ξ K)
    {u : ℝ} (hu : u ∈ J ∩ K) (he : ζ u = ξ u) : EqOn ζ ξ (J ∩ K) := by
  have hc : IsPreconnected (J ∩ K) :=
    (hJc.ordConnected.inter hKc.ordConnected).isPreconnected
  exact nativeMoserSolvedOn_eqOn A B η hA hB hη (hJo.inter hKo) hc
    (hζ.mono inter_subset_left) (hξ.mono inter_subset_right) hu he

omit [IsManifold 𝓘(ℝ,H) ∞ M] [FiniteDimensional ℝ H] [T2Space M] in
/-- At one fixed initial phase the actual trajectory is continuous on
the entire closed interval, including its endpoints. -/
theorem continuous_time (F : NativeMoserComparisonCurves A B η) (q : T × M) :
    Continuous (fun u : T => F.eval (q,u)) := by
  obtain ⟨J,ζ,_,_,hJ,hζ,he⟩ := F.realizes q
  have h : ContinuousOn ζ (Set.Icc (0:ℝ) 1) := hζ.continuousOn.mono hJ
  have hc : Continuous (fun u : T => ζ u.val) := continuousOn_iff_continuous_restrict.mp h
  have heq : (fun u : T => ζ u.val) = (fun u : T => F.eval (q,u)) := funext he
  rwa [heq] at hc

/-- Restarting one and the same time-dependent equation at the actual
point reached by a legal comparison time yields the original curve. -/
theorem eval_restart (F : NativeMoserComparisonCurves A B η)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    (q : T × M) (u v : T) :
    F.eval ((u,F.eval (q,u)),v) = F.eval (q,v) := by
  obtain ⟨J,ζ,hJo,hJc,hJI,hζ,hEq⟩ := F.realizes q
  let r : T × M := (u,F.eval (q,u))
  obtain ⟨K,ξ,hKo,hKc,hKI,hξ,hEq'⟩ := F.realizes r
  have he : ξ u.val = ζ u.val := by
    rw [hEq' u,hEq u,F.initial r]
  have he' := equal_on_overlap hA hB hη hKo hJo hKc hJc hξ hζ
    ⟨hKI u.property,hJI u.property⟩ he (x := v.val) ⟨hKI v.property,hJI v.property⟩
  simpa only [hEq',hEq,r] using he'

/-- The time-u to time-v map is locally computed by any genuine
relative patch covering the current phase and elapsed evaluation time.
This exact equality also holds when the local ball crosses an endpoint. -/
theorem eval_patch (F : NativeMoserComparisonCurves A B η)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    (P : NativeMoserRelativePatch A B η) (q : T × M) (u v : T)
    (hP : (u.val,F.eval (q,u)) ∈ P.source)
    (hv : v.val-u.val ∈ Metric.ball (0:ℝ) P.radius) :
    F.eval (q,v) = P.eval ((u.val,F.eval (q,u)),v.val-u.val) := by
  obtain ⟨J,ζ,hJo,hJc,hJI,hζ,hEq⟩ := F.realizes q
  let r : ℝ × M := (u.val,F.eval (q,u))
  let ξ : ℝ → M := fun t => P.eval (r,t-u.val)
  let K := Metric.ball u.val P.radius
  have hξ : NativeMoserSolvedOn A B η ξ K := P.solves r hP
  have he : ζ u.val = ξ u.val := by
    rw [hEq u]
    simpa only [ξ,sub_self,r] using (P.initial_value r hP).symm
  have hku : u.val ∈ K := Metric.mem_ball_self P.radius_pos
  have hkv : v.val ∈ K := by
    simpa only [K,Metric.mem_ball,Real.dist_eq,sub_zero] using hv
  have h' := equal_on_overlap hA hB hη hJo Metric.isOpen_ball hJc
    ((convex_ball u.val P.radius).isPreconnected) hζ hξ ⟨hJI u.property,hku⟩ he
    (x := v.val) ⟨hJI v.property,hkv⟩
  simpa only [hEq,ξ,r] using h'

/-- Joint continuity in initial time, initial point, and evaluation time.
This is deduced from the actual local continuous maps, not assumed
for the chosen full curves. For each initial phase q the good times
are both open and closed: at a limit of good times, use a patch near
the target phase and restart at a nearby good time in that patch. -/
theorem continuous_eval (F : NativeMoserComparisonCurves A B η)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth) :
    Continuous F.eval := by
  rw [continuous_iff_continuousAt]
  rintro ⟨q,t⟩
  let U : Set T := {v | ContinuousAt (fun r : T × M => F.eval (r,v)) q}
  have hbP (v : T) :
      ∃ P : NativeMoserRelativePatch A B η, (v.val,F.eval (q,v)) ∈ P.source := by
    obtain ⟨J,ζ,_,_,hI,hζ,he⟩ := F.realizes q
    have hnd := (hζ v.val (hI v.property)).2
    rw [he v] at hnd
    exact nativeMoserRelativePatch_exists A B η hA hB hη (v.val,F.eval (q,v)) hnd
  have slice (v : T) (hv : ContinuousAt F.eval (q,v)) : v ∈ U := by
    let l : T × M → (T × M) × T := fun x => (x,v)
    have hl : Continuous l := continuous_id.prodMk continuous_const
    exact (ContinuousAt.comp (f := l) (x := q) hv hl.continuousAt)
  have base : q.1 ∈ U := by
    obtain ⟨P,hP⟩ := hbP q.1
    let L : (T × M) × T → (ℝ × M) × ℝ :=
      fun x => ((x.1.1.val,x.1.2),x.2.val-x.1.1.val)
    have hL : Continuous L :=
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_subtype_val.comp continuous_snd).sub
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))
    let W := P.source ×ˢ Metric.ball (0:ℝ) P.radius
    have hW : IsOpen W := P.open_source.prod Metric.isOpen_ball
    have hLW : L (q,q.1) ∈ W := ⟨by simpa only [F.initial] using hP,
      by change q.1.val-q.1.val ∈ Metric.ball (0:ℝ) P.radius
         rw [sub_self]; exact Metric.mem_ball_self P.radius_pos⟩
    have hpc : ContinuousAt P.eval (L (q,q.1)) :=
      (P.continuous_eval _ hLW).continuousAt (hW.mem_nhds hLW)
    have he : F.eval =ᶠ[𝓝 (q,q.1)] P.eval ∘ L := by
      filter_upwards [hL.continuousAt (hW.mem_nhds hLW)] with z hz
      change L z ∈ W at hz
      have ha : (z.1.1.val,F.eval (z.1,z.1.1)) ∈ P.source := by
        simpa only [F.initial] using hz.1
      simpa only [Function.comp_apply,L,F.initial] using F.eval_patch hA hB hη P z.1 z.1.1 z.2 ha hz.2
    have hc : ContinuousAt F.eval (q,q.1) :=
      (hpc.comp hL.continuousAt).congr_of_eventuallyEq he
    exact slice q.1 hc
  have propagate (P : NativeMoserRelativePatch A B η) (u v : T) (hu : u ∈ U)
      (hP : (u.val,F.eval (q,u)) ∈ P.source)
      (hv : v.val-u.val ∈ Metric.ball (0:ℝ) P.radius) :
      ContinuousAt F.eval (q,v) := by
    let L : (T × M) × T → (ℝ × M) × ℝ :=
      fun x => ((u.val,F.eval (x.1,u)),x.2.val-u.val)
    have hu' : ContinuousAt (fun r : T × M => F.eval (r,u)) q := hu
    have hq : ContinuousAt (fun x : (T × M) × T => F.eval (x.1,u)) (q,v) :=
      ContinuousAt.comp (f := Prod.fst) (x := (q,v)) hu' continuous_fst.continuousAt
    have hv' : Continuous (fun x : (T × M) × T => x.2.val-u.val) :=
      (continuous_subtype_val.comp continuous_snd).sub continuous_const
    have hl : ContinuousAt (fun _ : (T × M) × T => u.val) (q,v) := continuousAt_const
    have hr : ContinuousAt (fun x : (T × M) × T => x.2.val-u.val) (q,v) := hv'.continuousAt
    have hL : ContinuousAt L (q,v) := (hl.prodMk hq).prodMk hr
    let W := P.source ×ˢ Metric.ball (0:ℝ) P.radius
    have hW : IsOpen W := P.open_source.prod Metric.isOpen_ball
    have hLW : L (q,v) ∈ W := ⟨hP,hv⟩
    have hpc : ContinuousAt P.eval (L (q,v)) :=
      (P.continuous_eval _ hLW).continuousAt (hW.mem_nhds hLW)
    have he : F.eval =ᶠ[𝓝 (q,v)] P.eval ∘ L := by
      filter_upwards [hL (hW.mem_nhds hLW)] with x hx
      change L x ∈ W at hx
      exact F.eval_patch hA hB hη P x.1 u x.2 hx.1 hx.2
    exact (hpc.comp hL).congr_of_eventuallyEq he
  have hUo : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨P,hP⟩ := hbP u
    let W : Set T := (fun v : T => v.val-u.val) ⁻¹' Metric.ball (0:ℝ) P.radius
    have hWo : IsOpen W :=
      Metric.isOpen_ball.preimage (continuous_subtype_val.sub continuous_const)
    have huW : u ∈ W := by
      change u.val-u.val ∈ Metric.ball (0:ℝ) P.radius
      rw [sub_self]; exact Metric.mem_ball_self P.radius_pos
    refine Filter.mem_of_superset (hWo.mem_nhds huW) ?_
    intro v hv
    exact slice v (propagate P u v hu hP hv)
  have hUc : IsClosed U := by
    apply closure_subset_iff_isClosed.mp
    intro v hv
    obtain ⟨P,hP⟩ := hbP v
    let W : Set T := ((fun u : T => (u.val,F.eval (q,u))) ⁻¹' P.source) ∩
      ((fun u : T => v.val-u.val) ⁻¹' Metric.ball (0:ℝ) P.radius)
    have hWo : IsOpen W :=
      (P.open_source.preimage (continuous_subtype_val.prodMk (F.continuous_time q))).inter
        (Metric.isOpen_ball.preimage (continuous_const.sub continuous_subtype_val))
    have hvW : v ∈ W := ⟨hP,by
      change v.val-v.val ∈ Metric.ball (0:ℝ) P.radius
      rw [sub_self]; exact Metric.mem_ball_self P.radius_pos⟩
    obtain ⟨u,huW,hu⟩ := mem_closure_iff.mp hv W hWo hvW
    exact slice v (propagate P u v hu huW.1 huW.2)
  letI : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Icc
  have hAll : U = Set.univ := (isClopen_iff.mp ⟨hUc,hUo⟩).resolve_left
    (Set.nonempty_iff_ne_empty.mp ⟨q.1,base⟩)
  have ht : t ∈ U := hAll.symm ▸ Set.mem_univ t
  obtain ⟨P,hP⟩ := hbP t
  exact propagate P t t ht hP (by rw [sub_self]; exact Metric.mem_ball_self P.radius_pos)

/-- The time evolution at any two legal times is an actual
homeomorphism; its inverse is the same ODE restarted at the later
(or earlier) time, not the negative autonomous approximation. -/
def timeHomeomorph (F : NativeMoserComparisonCurves A B η)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth) (s t : T) : M ≃ₜ M where
  toFun p := F.eval ((s,p),t)
  invFun p := F.eval ((t,p),s)
  left_inv p := (F.eval_restart hA hB hη (s,p) t s).trans (F.initial (s,p))
  right_inv p := (F.eval_restart hA hB hη (t,p) s t).trans (F.initial (t,p))
  continuous_toFun := (F.continuous_eval hA hB hη).comp
    ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  continuous_invFun := (F.continuous_eval hA hB hη).comp
    ((continuous_const.prodMk continuous_id).prodMk continuous_const)

end NativeMoserComparisonCurves
end General

section Strip

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]

local instance jointTimeMoserCylinderChart : ChartedSpace (E × ℝ) (Z × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd E ℝ) (Z × ℝ))

local instance jointTimeMoserCylinderManifold : IsManifold 𝓘(ℝ,E × ℝ) ∞ (Z × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) Z ℝ

variable (ε : ℝ) [FiniteDimensional ℝ E] [CompactSpace Z] [T2Space Z]
local notation "S" => NativeMoserStripType (Z := Z) ε
local notation "V" => E × ℝ

variable (a : NativeCircleAction E Z) (A B : Form (E × ℝ) (NativeMoserStripType (Z := Z) ε) 2)
    (hAsm : A.IsSmooth) (hBsm : B.IsSmooth)
    (hΔ : (B-A).IsSmooth) (hD : (nativeMoserStripAction ε a).Horizontal (B-A))
    (hA : ∀ (p : NativeMoserStripType (Z := Z) ε) (v : E × ℝ), Form.eval₂ A p (nativeStripMoserPeriodOneGenerator ε a p) v = v.2)
    (hB : ∀ (p : NativeMoserStripType (Z := Z) ε) (v : E × ℝ), Form.eval₂ B p (nativeStripMoserPeriodOneGenerator ε a p) v = v.2)
    (hND : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p : NativeMoserStripType (Z := Z) ε,
      nondegenerateTensor (show NativeAlt (E × ℝ) 2 from nativeAffineTwoForms A B s p))

include hAsm hBsm hΔ hD hA hB hND in
/-- True continuation between any two times in the closed comparison
interval. The affine time grid advances forward or backward in the
very same differential equation, without resetting its time variable. -/
theorem nativeStripMoser_continuation_between (s t : T) (p : S) :
    ∃ (J : Set ℝ) (ζ : ℝ → S), IsOpen J ∧ IsPreconnected J ∧
      (s.val ∈ J ∧ t.val ∈ J) ∧ ζ s.val = p ∧
      NativeMoserSolvedOn A B (nativeStripRelativePrimitive ε (B-A)) ζ J := by
  let x := nativeStripMoserMoment ε p
  let η := nativeStripRelativePrimitive ε (B-A)
  have hη : η.IsSmooth := nativeStripRelativePrimitive_smooth ε _ hΔ
  obtain ⟨d,hd,huniform⟩ := nativeStripMoserCompactLevel_uniform ε A B hAsm hBsm hΔ hND x p.property
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (show 0 < d/2 by positivity)
  let n : ℕ := m+1
  have hn : (0:ℝ) < (n:ℝ) := by unfold n; positivity
  let b : ℝ := 1 / (n:ℝ)
  have hb : 0 < b := by unfold b; positivity
  have hbd : b < d/2 := by simpa only [b,n,Nat.cast_add,Nat.cast_one] using hm
  let lam : ℕ → ℝ := fun k => (k:ℝ) * b
  let g : ℕ → ℝ := fun k => (1-lam k)*s.val + lam k*t.val
  let J : ℕ → Set ℝ := fun k => Set.Ioo (min s.val (g k)-d/2) (max s.val (g k)+d/2)
  have hLam0 : lam 0 = 0 := by simp [lam]
  have hLamn : lam n = 1 := by
    change (n:ℝ) * (1/(n:ℝ)) = 1
    field_simp [ne_of_gt hn]
  have hg0 : g 0 = s.val := by simp [g,hLam0]
  have hgn : g n = t.val := by simp [g,hLamn]
  have hstep (k : ℕ) : |g (k+1)-g k| < d/2 := by
    have hLam : lam (k+1) = lam k + b := by simp [lam,add_mul]
    have he : g (k+1)-g k = b*(t.val-s.val) := by simp only [g,hLam]; ring
    have ht : |t.val-s.val| ≤ 1 := by
      exact abs_le.mpr ⟨by linarith only [t.property.1,s.property.2],
        by linarith only [t.property.2,s.property.1]⟩
    rw [he,abs_mul,abs_of_pos hb]
    exact lt_of_le_of_lt (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht hb.le) hbd
  have hgt (k : ℕ) (hk : k ≤ n) : g k ∈ Set.Icc (0:ℝ) 1 := by
    have h0 : 0 ≤ lam k := by unfold lam; positivity
    have h1 : lam k ≤ 1 := by
      calc
        lam k ≤ lam n := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hb.le
        _ = 1 := hLamn
    exact (convex_Icc (0:ℝ) 1) s.property t.property
      (sub_nonneg.mpr h1) h0 (by ring)
  have hJ (k : ℕ) : IsOpen (J k) := isOpen_Ioo
  have hC (k : ℕ) : IsPreconnected (J k) := (convex_Ioo _ _).isPreconnected
  have hJs (k : ℕ) : s.val ∈ J k := by
    constructor
    · linarith only [min_le_left s.val (g k),hd]
    · linarith only [le_max_left s.val (g k),hd]
  have hJg (k : ℕ) : g k ∈ J k := by
    constructor
    · linarith only [min_le_right s.val (g k),hd]
    · linarith only [le_max_right s.val (g k),hd]
  have hcover (k : ℕ) : J (k+1) ⊆ J k ∪ Metric.ball (g k) d := by
    intro u hu
    by_cases ho : u ∈ J k
    · exact Or.inl ho
    right
    change min s.val (g (k+1))-d/2 < u ∧ u < max s.val (g (k+1))+d/2 at hu
    change ¬(min s.val (g k)-d/2 < u ∧ u < max s.val (g k)+d/2) at ho
    rw [not_and_or] at ho
    rw [Real.ball_eq_Ioo]
    obtain ⟨hl,hr⟩ := abs_lt.mp (hstep k)
    rcases ho with hlo | hro
    · have hlo' := le_of_not_gt hlo
      have h : g (k+1)-d/2 < u := by
        by_cases hle : s.val ≤ g (k+1)
        · have hm' := hu.1
          rw [min_eq_left hle] at hm'
          linarith only [hlo',hm',min_le_left s.val (g k)]
        · simpa only [min_eq_right (le_of_not_ge hle)] using hu.1
      exact ⟨by linarith only [hl,h],by linarith only [hlo',min_le_right s.val (g k),hd]⟩
    · have hro' := le_of_not_gt hro
      have h : u < g (k+1)+d/2 := by
        by_cases hle : g (k+1) ≤ s.val
        · have hm' := hu.2
          rw [max_eq_left hle] at hm'
          linarith only [hro',hm',le_max_left s.val (g k)]
        · simpa only [max_eq_right (le_of_not_ge hle)] using hu.2
      exact ⟨by linarith only [hro',le_max_right s.val (g k),hd],by linarith only [hr,h]⟩
  have hpaths (k : ℕ) (hk : k ≤ n) :
      ∃ ζ : ℝ → S, ζ s.val = p ∧ NativeMoserSolvedOn A B η ζ (J k) := by
    induction k with
    | zero =>
      obtain ⟨P,hP,hPd⟩ := huniform s.val s.property p (by rfl)
      let ζ : ℝ → S := fun u => P.eval ((s.val,p),u-s.val)
      have hi : ζ s.val = p := by simpa only [ζ,sub_self] using P.initial_value (s.val,p) hP
      refine ⟨ζ,hi,(P.solves_at_le hP hPd).mono ?_⟩
      intro u hu
      rw [Real.ball_eq_Ioo]
      change min s.val (g 0)-d/2 < u ∧ u < max s.val (g 0)+d/2 at hu
      rw [hg0,min_self,max_self] at hu
      exact ⟨by linarith only [hd,hu.1],by linarith only [hd,hu.2]⟩
    | succ k ih =>
      have hkn := Nat.le_of_succ_le hk
      obtain ⟨ζ,hζs,hζ⟩ := ih hkn
      let u := g k
      let p' := ζ u
      have hp' : p' ∈ nativeMoserCompactLevel ε x := by
        have he := nativeStripMoserSolvedOn_preserves_level ε a A B hΔ hD hA hB
          (hJ k) (hC k) hζ (hJg k) (hJs k)
        rwa [hζs] at he
      obtain ⟨P,hP,hPd⟩ := huniform u (hgt k hkn) p' hp'
      let ξ : ℝ → S := fun v => P.eval ((u,p'),v-u)
      let K := Metric.ball u d
      have hξ : NativeMoserSolvedOn A B η ξ K := P.solves_at_le hP hPd
      have he : ζ u = ξ u := by simpa only [ξ,sub_self,p'] using (P.initial_value (u,p') hP).symm
      have hEq := NativeMoserComparisonCurves.equal_on_overlap hAsm hBsm hη
        (hJ k) Metric.isOpen_ball (hC k) (convex_ball u d).isPreconnected hζ hξ
        ⟨hJg k,Metric.mem_ball_self hd⟩ he
      obtain ⟨ψ,hψ,_,hsol⟩ := nativeMoserSolvedOn_glue (hJ k) Metric.isOpen_ball hζ hξ hEq
      exact ⟨ψ,(hψ (hJs k)).trans hζs,hsol.mono (hcover k)⟩
  obtain ⟨ζ,hζs,hζ⟩ := hpaths n le_rfl
  refine ⟨J n,ζ,hJ n,hC n,⟨hJs n,?_⟩,hζs,hζ⟩
  rw [← hgn]
  exact hJg n

include hAsm hBsm hΔ hD hA hB hND in
/-- Both legal directions glue on their real overlap; the resulting
actual curve starts at the supplied arbitrary time and point and
continues across an open time interval containing all of [0,1]. -/
theorem nativeStripMoser_continuation_any_start (q : T × S) :
    ∃ (J : Set ℝ) (ζ : ℝ → S), IsOpen J ∧ IsPreconnected J ∧
      Set.Icc (0:ℝ) 1 ⊆ J ∧ ζ q.1.val = q.2 ∧
      NativeMoserSolvedOn A B (nativeStripRelativePrimitive ε (B-A)) ζ J := by
  let t₀ : T := ⟨0,by simp⟩
  let t₁ : T := ⟨1,by simp⟩
  obtain ⟨J,ζ,hJo,hJc,hJt,hζs,hζ⟩ :=
    nativeStripMoser_continuation_between ε a A B hAsm hBsm hΔ hD hA hB hND q.1 t₀ q.2
  obtain ⟨K,ξ,hKo,hKc,hKt,hξs,hξ⟩ :=
    nativeStripMoser_continuation_between ε a A B hAsm hBsm hΔ hD hA hB hND q.1 t₁ q.2
  have hη := nativeStripRelativePrimitive_smooth ε (B-A) hΔ
  have hEq := NativeMoserComparisonCurves.equal_on_overlap hAsm hBsm hη hJo hKo hJc hKc hζ hξ
    ⟨hJt.1,hKt.1⟩ (hζs.trans hξs.symm)
  obtain ⟨ψ,hψ,_,hsol⟩ := nativeMoserSolvedOn_glue hJo hKo hζ hξ hEq
  have hc : IsPreconnected (J ∪ K) := IsPreconnected.union q.1.val hJt.1 hKt.1 hJc hKc
  exact ⟨J ∪ K,ψ,hJo.union hKo,hc,hc.Icc_subset (Or.inl hJt.2) (Or.inr hKt.2),
    (hψ hJt.1).trans hζs,hsol⟩

/-- Actual signed-time solution family on the whole comparison
interval. Its true joint continuity and time-map homeomorphisms follow
from the general lemmas and need no assumed dependence. -/
def nativeStripMoserComparisonCurves :
    NativeMoserComparisonCurves A B (nativeStripRelativePrimitive ε (B-A)) := by
  let h := nativeStripMoser_continuation_any_start ε a A B hAsm hBsm hΔ hD hA hB hND
  let ζ : (T × S) → ℝ → S := fun q => (Classical.choose_spec (h q)).choose
  have hs (q : T × S) :
      IsOpen (h q).choose ∧ IsPreconnected (h q).choose ∧
        Set.Icc (0:ℝ) 1 ⊆ (h q).choose ∧ ζ q q.1.val = q.2 ∧
        NativeMoserSolvedOn A B (nativeStripRelativePrimitive ε (B-A)) (ζ q) (h q).choose :=
    (Classical.choose_spec (h q)).choose_spec
  exact ⟨fun z => ζ z.1 z.2.val,fun q => (hs q).2.2.2.1,
    fun q => ⟨(h q).choose,ζ q,(hs q).1,(hs q).2.1,(hs q).2.2.1,(hs q).2.2.2.2,fun _ => rfl⟩⟩

/-- The genuine whole comparison family preserves the literal strip
moment coordinate for every legal initial and evaluation time. -/
theorem nativeStripMoserComparisonCurves_preserves_level (q : T × S) (t : T) :
    nativeStripMoserMoment ε
      ((nativeStripMoserComparisonCurves ε a A B hAsm hBsm hΔ hD hA hB hND).eval (q,t)) =
    nativeStripMoserMoment ε q.2 := by
  let F := nativeStripMoserComparisonCurves ε a A B hAsm hBsm hΔ hD hA hB hND
  obtain ⟨J,ζ,hJo,hJc,hJI,hζ,hEq⟩ := F.realizes q
  have he := nativeStripMoserSolvedOn_preserves_level ε a A B hΔ hD hA hB hJo hJc hζ
    (hJI t.property) (hJI q.1.property)
  rwa [hEq t,hEq q.1,F.initial] at he

end Strip
end CannasHarness.Smooth.Ch30NativeMoser
