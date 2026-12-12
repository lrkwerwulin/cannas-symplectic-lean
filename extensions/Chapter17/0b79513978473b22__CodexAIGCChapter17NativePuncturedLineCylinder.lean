import CannasHarness.CodexAIGCChapter17NativeCylinderExact

/-! The actual two signs of the punctured real line are separately
smooth cylinders: v=±exp(t), with the log-radius inverse on each.
This file proves exactness across the actual disconnected punctured
line, rather than assuming a connected intersection. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
noncomputable section
open Set Metric Module IsManifold Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch17Sphere
open Ch30CartanPrincipal Ch30NativeMoser Ch06Homotopy

section Locality

variable {F M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace F M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace E N]

theorem local_pullback_eq {k : ℕ} (A : Form E N k)
    {f g : M → N} {p : M} (h : f =ᶠ[𝓝 p] g) :
    Form.pullback (E := F) f A p = Form.pullback (E := F) g A p := by
  let X : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) f p
  let Y : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) g p
  have hv : X = Y := h.mfderiv_eq
  let a : E [⋀^Fin k]→L[ℝ] ℝ := A (f p)
  let b : E [⋀^Fin k]→L[ℝ] ℝ := A (g p)
  let T : N → E [⋀^Fin k]→L[ℝ] ℝ := fun q ↦ A q
  have hq : a = b := congrArg T h.eq_of_nhds
  change a.compContinuousLinearMap X = b.compContinuousLinearMap Y
  rw [hv,hq]

theorem local_scalar_d_eq {f g : M → ℝ} {p : M} (h : f =ᶠ[𝓝 p] g) :
    scalarDifferentialForm (E := F) f p = scalarDifferentialForm (E := F) g p := by
  let X : F →L[ℝ] ℝ := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) f p
  let Y : F →L[ℝ] ℝ := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) g p
  have hv : X = Y := h.mfderiv_eq
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg (fun L : F →L[ℝ] ℝ ↦ L (v 0)) hv

end Locality

section Signs

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,E × ℝ)

local instance signLineChart : ChartedSpace (E × ℝ) (M × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd E ℝ) (M × ℝ))
local instance signLineManifold : IsManifold IP ∞ (M × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := IE) (I' := IR) M ℝ

local instance signPunctureChart : ChartedSpace (E × ℝ) (M × puncture ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd E ℝ) (M × puncture ℝ))
local instance signPunctureManifold : IsManifold IP ∞ (M × puncture ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := IE) (I' := IR) M (puncture ℝ)

def signExpLine (positive : Bool) (t : ℝ) : puncture ℝ :=
  if positive then ⟨Real.exp t,Real.exp_ne_zero t⟩
  else ⟨-Real.exp t,neg_ne_zero.mpr (Real.exp_ne_zero t)⟩

def punctureLogLine (t : puncture ℝ) : ℝ := Real.log ‖(t : ℝ)‖

theorem signExpLine_smooth (b : Bool) : ContMDiff IR IR ∞ (signExpLine b) := by
  apply (ContMDiff.subtypeVal_comp_iff (puncture ℝ) _).mp
  cases b
  · exact Real.contDiff_exp.neg.contMDiff
  · exact Real.contDiff_exp.contMDiff

theorem punctureLogLine_smooth : ContMDiff IR IR ∞ punctureLogLine := by
  intro t
  have ht : 0 < ‖(t : ℝ)‖ := norm_pos_iff.mpr t.property
  have h : ContDiffAt ℝ ∞ (fun x : ℝ ↦ Real.log ‖x‖) (t : ℝ) :=
    (Real.contDiffAt_log.mpr ht.ne').comp _ (contDiffAt_norm ℝ t.property)
  exact (contMDiffAt_subtype_iff (U := puncture ℝ)).mpr h.contMDiffAt

theorem signExpLine_punctureLogLine_pos (t : puncture ℝ) (h : 0 < (t : ℝ)) :
    signExpLine true (punctureLogLine t) = t := by
  apply Subtype.ext
  change Real.exp (Real.log ‖(t : ℝ)‖) = (t : ℝ)
  rw [Real.norm_of_nonneg h.le,Real.exp_log h]

theorem signExpLine_punctureLogLine_neg (t : puncture ℝ) (h : (t : ℝ) < 0) :
    signExpLine false (punctureLogLine t) = t := by
  apply Subtype.ext
  change -Real.exp (Real.log ‖(t : ℝ)‖) = (t : ℝ)
  rw [Real.norm_of_nonpos h.le,Real.exp_log (neg_pos.mpr h),neg_neg]

/-- Actual degree-one exactness on the product with the punctured
real line, by treating both true cylinder components. -/
theorem puncturedLineCylinder_closed_one_exact
    (hBase : ∀ (A : Form E M 1), A.IsSmooth → A.IsClosed →
      ∃ f : M → ℝ, ContMDiff IE IR ∞ f ∧ scalarDifferentialForm (E := E) f = A)
    (A : Form (E × ℝ) (M × puncture ℝ) 1) (hA : A.IsSmooth) (hc : A.IsClosed) :
    ∃ f : M × puncture ℝ → ℝ, ContMDiff IP IR ∞ f ∧
      scalarDifferentialForm (E := E × ℝ) f = A := by
  let j (b : Bool) : M × ℝ → M × puncture ℝ := Prod.map id (signExpLine b)
  let r : M × puncture ℝ → M × ℝ := Prod.map id punctureLogLine
  have hj (b : Bool) : ContMDiff IP IP ∞ (j b) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst.prodMk ((signExpLine_smooth b).comp contMDiff_snd)
  have hr : ContMDiff IP IP ∞ r := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst.prodMk (punctureLogLine_smooth.comp contMDiff_snd)
  letI : IsManifold IP ∞ (M × ℝ) := signLineManifold
  have hPr (b : Bool) : ∃ f : M × ℝ → ℝ, ContMDiff IP IR ∞ f ∧
      scalarDifferentialForm (E := E × ℝ) f = Form.pullback (j b) A := by
    let W : Form (E × ℝ) (M × ℝ) 1 := Form.pullback (j b) A
    have hW : W.IsSmooth := nativePullback_isSmooth A hA (hj b)
    have hWc : W.IsClosed := nativeCollarForm_pullback_isClosed A hA hc (j b) (hj b)
    exact cylinderOne_exact hBase W hW hWc
  obtain ⟨fPos,hfPos,hePos⟩ := hPr true
  obtain ⟨fNeg,hfNeg,heNeg⟩ := hPr false
  let g : M × puncture ℝ → ℝ := fun q ↦ if 0 < (q.2 : ℝ) then fPos (r q) else fNeg (r q)
  have hC : Continuous (fun p : M × puncture ℝ ↦ (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hlPos (p : M × puncture ℝ) (hp : 0 < (p.2 : ℝ)) :
      (g =ᶠ[𝓝 p] fPos ∘ r) ∧ ((j true) ∘ r =ᶠ[𝓝 p] id) := by
    have hv : ∀ᶠ q : M × puncture ℝ in 𝓝 p, 0 < (q.2 : ℝ) :=
      hC.continuousAt.eventually (lt_mem_nhds hp)
    refine ⟨hv.mono (fun q hq ↦ if_pos hq), hv.mono (fun q hq ↦ ?_)⟩
    change (q.1,signExpLine true (punctureLogLine q.2)) = q
    rw [signExpLine_punctureLogLine_pos q.2 hq]
  have hlNeg (p : M × puncture ℝ) (hp : (p.2 : ℝ) < 0) :
      (g =ᶠ[𝓝 p] fNeg ∘ r) ∧ ((j false) ∘ r =ᶠ[𝓝 p] id) := by
    have hv : ∀ᶠ q : M × puncture ℝ in 𝓝 p, (q.2 : ℝ) < 0 :=
      hC.continuousAt.eventually (gt_mem_nhds hp)
    refine ⟨hv.mono (fun q hq ↦ if_neg (not_lt_of_ge hq.le)), hv.mono (fun q hq ↦ ?_)⟩
    change (q.1,signExpLine false (punctureLogLine q.2)) = q
    rw [signExpLine_punctureLogLine_neg q.2 hq]
  have hbase (p : M × puncture ℝ) : (p.2 : ℝ) < 0 ∨ 0 < (p.2 : ℝ) :=
    lt_or_gt_of_ne p.2.property
  have hd (b : Bool) (f : M × ℝ → ℝ) (hf : ContMDiff IP IR ∞ f)
      (he : scalarDifferentialForm (E := E × ℝ) f = Form.pullback (j b) A)
      (p : M × puncture ℝ) (hn : g =ᶠ[𝓝 p] f ∘ r) (hj₀ : (j b) ∘ r =ᶠ[𝓝 p] id) :
      scalarDifferentialForm (E := E × ℝ) g p = A p := by
    rw [local_scalar_d_eq hn, ← scalar_d_pullback hr hf,he,← tubularPullback_comp (j b) r (hj b) hr,
      local_pullback_eq A hj₀,tubularPullback_id]
  refine ⟨g,?_,funext (fun p ↦ ?_)⟩
  · intro p
    rcases hbase p with hn|hp
    · exact ((hfNeg.comp hr) p).congr_of_eventuallyEq (hlNeg p hn).1
    · exact ((hfPos.comp hr) p).congr_of_eventuallyEq (hlPos p hp).1
  · rcases hbase p with hn|hp
    · exact hd false fNeg hfNeg heNeg p (hlNeg p hn).1 (hlNeg p hn).2
    · exact hd true fPos hfPos hePos p (hlPos p hp).1 (hlPos p hp).2

end Signs

end CannasHarness.Smooth.Ch17Sphere
