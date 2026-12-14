import CannasHarness.Chapter23ActualCircleLocalReducedSmooth

/-! In the same real four-dimensional ambient chart, compare the
varying genuine two-forms on a true open overlap of two original
orbit-coordinate charts. The moving group-time derivative is kept
and annihilated by the actual moment-map equation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
noncomputable section
open Function Filter Set Topology
open scoped ContDiff

namespace CannasHarness.Ch23CircleVaryingReducedOverlap
open Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta Ch23CircleSameCoordinateCharts
    Ch23CircleFourCoordinateReduction Ch23CircleLocalReducedSmooth

/-- The law of the original real-time action identifies the moving
time derivative with the actual generator at its target. The
Fréchet derivative retains the term involving the true `dτ`. -/
private theorem actual_sweep_split
    (flow : ℝ × Amb → Amb) (σ₁ σ₂ : Eta → Amb) (C : Eta → Eta) (τ : Eta → ℝ) (y : Eta)
    (hσ₁ : DifferentiableAt ℝ σ₁ y) (hσ₂ : DifferentiableAt ℝ σ₂ (C y))
    (hC : DifferentiableAt ℝ C y) (hτ : DifferentiableAt ℝ τ y)
    (hf : DifferentiableAt ℝ flow (τ y,σ₁ y))
    (he : σ₂ ∘ C =ᶠ[𝓝 y] (fun z ↦ flow (τ z,σ₁ z)))
    (hact : (fun r : ℝ ↦ flow (r,σ₂ (C y))) =ᶠ[𝓝 (0 : ℝ)]
      (fun r : ℝ ↦ flow (τ y+r,σ₁ y))) :
    ∀ v : Eta,
      fderiv ℝ σ₂ (C y) (fderiv ℝ C y v) =
        fderiv ℝ (fun x : Amb ↦ flow (τ y,x)) (σ₁ y) (fderiv ℝ σ₁ y v) +
        fderiv ℝ τ y v • fderiv ℝ (fun r : ℝ ↦ flow (r,σ₂ (C y))) 0 (1 : ℝ) := by
  let B := fderiv ℝ flow (τ y,σ₁ y)
  let tx := (0 : Amb →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Amb)
  let ts := (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Amb)
  have whole := hf.hasFDerivAt.comp y (hτ.hasFDerivAt.prodMk hσ₁.hasFDerivAt)
  have hComp := (hσ₂.hasFDerivAt.comp y hC.hasFDerivAt).unique (whole.congr_of_eventuallyEq he)
  have hTime : HasFDerivAt (fun x : Amb ↦ (τ y,x)) tx (σ₁ y) :=
    (hasFDerivAt_const (τ y) (σ₁ y)).prodMk (hasFDerivAt_id _)
  have hSpace : fderiv ℝ (fun x : Amb ↦ flow (τ y,x)) (σ₁ y) = B.comp tx :=
    (hf.hasFDerivAt.comp (σ₁ y) hTime).fderiv
  have hs : HasFDerivAt (fun r : ℝ ↦ (τ y+r,σ₁ y)) ts 0 := by
    have hh : HasFDerivAt (fun r : ℝ ↦ τ y+r) (0 + ContinuousLinearMap.id ℝ ℝ) 0 :=
      (hasFDerivAt_const (τ y) (0 : ℝ)).add (hasFDerivAt_id (0 : ℝ))
    simpa only [zero_add] using hh.prodMk (hasFDerivAt_const (σ₁ y) (0 : ℝ))
  have hf' : HasFDerivAt flow B ((τ y)+(0 : ℝ),σ₁ y) := by
    simpa only [add_zero] using hf.hasFDerivAt
  have hShift : HasFDerivAt (fun r : ℝ ↦ flow (τ y+r,σ₁ y)) (B.comp ts) 0 := hf'.comp 0 hs
  have hOrigin : fderiv ℝ (fun r : ℝ ↦ flow (r,σ₂ (C y))) 0 = B.comp ts :=
    (hShift.congr_of_eventuallyEq hact).fderiv
  intro v
  have hleft := congrArg (fun f : Eta →L[ℝ] Amb ↦ f v) hComp
  change fderiv ℝ σ₂ (C y) (fderiv ℝ C y v) =
    B (fderiv ℝ τ y v,fderiv ℝ σ₁ y v) at hleft
  rw [hleft,hSpace,hOrigin]
  change B (fderiv ℝ τ y v,fderiv ℝ σ₁ y v) =
    B (0,fderiv ℝ σ₁ y v) + fderiv ℝ τ y v • B (1,0)
  rw [← map_smul,← map_add]
  congr 1
  exact Prod.ext (by simp [smul_eq_mul]) (by simp)

/-- Adding multiples of the actual null generator to both lifted
vectors does not change evaluation. This is used with the actual
derivative of the changing group time, not an assumed equality
of the two section pullbacks. -/
private theorem remove_vertical_terms (af : Two 4) (X U V : Amb) (a b : ℝ)
    (hU : af ![X,U] = 0) (hV : af ![X,V] = 0) :
    af ![U+a • X,V+b • X] = af ![U,V] := by
  have skew : af ![U,X] = 0 := by
    have he : (![X,U] : Fin 2 → Amb) ∘ Equiv.swap 0 1 = ![U,X] := by
      funext i
      fin_cases i <;> rfl
    have hn := af.toAlternatingMap.map_swap (v := ![X,U]) Fin.zero_ne_one
    rw [← he]
    exact hn.trans (by change -(af ![X,U]) = 0; rw [hU,neg_zero])
  have hXX : af ![X,X] = 0 := af.map_eq_zero_of_eq _ (by rfl) Fin.zero_ne_one
  have h2 (Y : Amb) (Z Z' : Amb) (c : ℝ) :
      af ![Y,Z+c • Z'] = af ![Y,Z] + c * af ![Y,Z'] := by
    change ((af.curryLeft Y).curryLeft (Z+c • Z')) ![] = _
    simp only [map_add,map_smul,ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    rfl
  have h1 (Y Y' Z : Amb) (c : ℝ) :
      af ![Y+c • Y',Z] = af ![Y,Z] + c * af ![Y',Z] := by
    change (af.curryLeft (Y+c • Y')) ![Z] = _
    simp only [map_add,map_smul,ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    rfl
  rw [h1,h2,h2,skew,hV,hXX]
  ring

/-- The actual ambient section of the original coordinate chart
lies in the actual zero moment level as a germ on its target. -/
private theorem actual_section_zero_germ
    (μ : Amb → ℝ) (flow : ℝ × Amb → Amb) (s : Eta → Amb) (u p : Amb)
    (h : AdaptedLocalResult flow s μ u p) (y : Eta) (hy : sectionEmbed y ∈ h.c.target) :
    μ ∘ ambientSection μ flow s u p h =ᶠ[𝓝 y] fun _ ↦ 0 := by
  have hn := sectionEmbed.continuous.continuousAt.preimage_mem_nhds (h.c.open_target.mem_nhds hy)
  filter_upwards [hn] with z hz
  have hs := h.c.map_target hz
  change μ (h.c.symm (sectionEmbed z)) = 0
  exact (h.moment_here _ hs).symm.trans
    (congrArg (fun a : Params ↦ a.2.1) (h.c.right_inv hz))

/-- On the same actual target, the ambient value of the native
zero-level chart section is the actual original ambient section. -/
private theorem levelValue_at
    (μ : Amb → ℝ) (flow : ℝ × Amb → Amb) (s : Eta → Amb) (u p : Amb) (hp : μ p = 0)
    (h : AdaptedLocalResult flow s μ u p) (y : Eta) (hy : sectionEmbed y ∈ h.c.target) :
    (levelSection μ flow s u p hp h y).val = ambientSection μ flow s u p h y := by
  let b := zeroChart μ flow s u p hp h
  have hyb : levelReindex.symm (0,y) ∈ b.target := by
    change zeroEmbed (levelReindex (levelReindex.symm (0,y))) ∈ h.c.target
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hy
  have hh := zeroChart_inclusion μ flow s u p hp h (b.map_target hyb)
  change ambientInverseRaw μ flow s u p h (includeZero (b (b.symm (levelReindex.symm (0,y))))) =
    (levelSection μ flow s u p hp h y).val at hh
  rw [b.right_inv hyb,ambient_raw_apply,reindex_zero_inclusion,ContinuousLinearEquiv.apply_symm_apply] at hh
  exact hh.symm

variable {G : Type} [Group G]
  (μ : Amb → ℝ) [MulAction G (ZeroFiber μ)]
  (flow : ℝ × Amb → Amb)
  (s₁ s₂ : Eta → Amb) (u₁ p₁ u₂ p₂ : Amb) (hp₁ : μ p₁ = 0) (hp₂ : μ p₂ = 0)
  (h₁ : AdaptedLocalResult flow s₁ μ u₁ p₁) (h₂ : AdaptedLocalResult flow s₂ μ u₂ p₂)
  (κ₁ κ₂ : OpenPartialHomeomorph (ActualQuotient (G := G) μ) Eta)

local notation "C" => (κ₁.symm.trans κ₂)
local notation "σ₁" => (ambientSection μ flow s₁ u₁ p₁ h₁)
local notation "σ₂" => (ambientSection μ flow s₂ u₂ p₂ h₂)
local notation "Z₁" => (levelSection μ flow s₁ u₁ p₁ hp₁ h₁)
local notation "Z₂" => (levelSection μ flow s₂ u₂ p₂ hp₂ h₂)
local notation "q₀" => (q (G := G) μ)

/-- On every point of the given genuine open overlap where the
original transition admits the supplied smooth real time lift,
the changing section has the correct vertical derivative and the
full varying native two-form transforms by the true quotient chart
transition. No global choice of a real time lift is assumed. -/
theorem actual_varying_reduced_overlap
    (U : Set Eta) (hU : IsOpen U) (hUC : U ⊆ (C).source)
    (τ : Eta → ℝ) (γ : ℝ → G) (w : Amb → Two 4)
    (hTargets : ∀ y ∈ U, sectionEmbed y ∈ h₁.c.target ∧ sectionEmbed (C y) ∈ h₂.c.target)
    (hκ₁ : ∀ y ∈ U, q₀ (Z₁ y) ∈ κ₁.source ∧ κ₁ (q₀ (Z₁ y)) = y)
    (hMove : ∀ y ∈ U, Z₂ (C y) = (γ (τ y)) • Z₁ y)
    (hActValue : ∀ y ∈ U, ((γ (τ y)) • Z₁ y : ZeroFiber μ).val = flow (τ y,σ₁ y))
    (hsOne : ∀ y ∈ U, ContDiffAt ℝ ∞ σ₁ y)
    (hsTwo : ∀ y ∈ U, ContDiffAt ℝ ∞ σ₂ (C y))
    (hC : ∀ y ∈ U, ContDiffAt ℝ ∞ C y)
    (hτ : ∀ y ∈ U, ContDiffAt ℝ ∞ τ y)
    (hf : ∀ y ∈ U, ContDiffAt ℝ ∞ flow (τ y,σ₁ y))
    (hact : ∀ y ∈ U, (fun r : ℝ ↦ flow (r,σ₂ (C y))) =ᶠ[𝓝 (0 : ℝ)]
      (fun r : ℝ ↦ flow (τ y+r,σ₁ y)))
    (hμ : ∀ y ∈ U, (fun x : Amb ↦ μ (flow (τ y,x))) =ᶠ[𝓝 (σ₁ y)] μ)
    (hmD : ∀ y ∈ U, DifferentiableAt ℝ μ (σ₂ (C y)))
    (hInv : ∀ y ∈ U, (w (σ₂ (C y))).compContinuousLinearMap
      (fderiv ℝ (fun x : Amb ↦ flow (τ y,x)) (σ₁ y)) = w (σ₁ y))
    (hHam : ∀ y ∈ U, ∀ a : Amb,
      w (σ₂ (C y)) ![fderiv ℝ (fun r : ℝ ↦ flow (r,σ₂ (C y))) 0 (1 : ℝ),a] =
        fderiv ℝ μ (σ₂ (C y)) a) :
    ∀ y ∈ U,
      q₀ (Z₁ y) = κ₁.symm y ∧ q₀ (Z₂ (C y)) = κ₂.symm (C y) ∧
      (∀ v : Eta,
        fderiv ℝ σ₂ (C y) (fderiv ℝ C y v) =
          fderiv ℝ (fun x : Amb ↦ flow (τ y,x)) (σ₁ y) (fderiv ℝ σ₁ y v) +
          fderiv ℝ τ y v • fderiv ℝ (fun r : ℝ ↦ flow (r,σ₂ (C y))) 0 (1 : ℝ)) ∧
      localTransverseForm μ flow s₁ u₁ p₁ h₁ w y =
        (localTransverseForm μ flow s₂ u₂ p₂ h₂ w (C y)).compContinuousLinearMap
          (fderiv ℝ C y) := by
  intro y hy
  have hn : σ₂ ∘ C =ᶠ[𝓝 y] fun z ↦ flow (τ z,σ₁ z) := by
    filter_upwards [hU.mem_nhds hy] with z hz
    change σ₂ (C z) = flow (τ z,σ₁ z)
    rw [← levelValue_at μ flow s₂ u₂ p₂ hp₂ h₂ (C z) (hTargets z hz).2,
       hMove z hz,hActValue z hz]
  have h0 : σ₂ (C y) = flow (τ y,σ₁ y) := hn.self_of_nhds
  have hd₁ := (hsOne y hy).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hd₂ := (hsTwo y hy).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hdc := (hC y hy).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hdt := (hτ y hy).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hdf := (hf y hy).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hj := actual_sweep_split flow σ₁ σ₂ C τ y hd₁ hd₂ hdc hdt hdf hn (hact y hy)
  have hq1 : q₀ (Z₁ y) = κ₁.symm y :=
    (κ₁.left_inv (hκ₁ y hy).1).symm.trans
      (congrArg (κ₁.symm : Eta → ActualQuotient (G := G) μ) (hκ₁ y hy).2)
  have hq2eq : q₀ (Z₂ (C y)) = q₀ (Z₁ y) := by
    rw [hMove y hy]
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨γ (τ y),rfl⟩)
  have hc2 : κ₁.symm y ∈ κ₂.source := (show y ∈ κ₁.symm.source ∩ κ₁.symm ⁻¹' κ₂.source from hUC hy).2
  have hq2 : q₀ (Z₂ (C y)) = κ₂.symm (C y) := by
    rw [hq2eq,hq1]
    exact (κ₂.left_inv hc2).symm
  refine ⟨hq1,hq2,hj,?_⟩
  let B := fderiv ℝ (fun x : Amb ↦ flow (τ y,x)) (σ₁ y)
  let R := fderiv ℝ σ₁ y
  let X := fderiv ℝ (fun r : ℝ ↦ flow (r,σ₂ (C y))) 0 (1 : ℝ)
  let af := w (σ₂ (C y))
  have hFix : HasFDerivAt (fun x : Amb ↦ flow (τ y,x)) B (σ₁ y) := by
    have ht : HasFDerivAt (fun x : Amb ↦ (τ y,x))
        ((0 : Amb →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Amb)) (σ₁ y) :=
      (hasFDerivAt_const (τ y) (σ₁ y)).prodMk (hasFDerivAt_id _)
    exact (hdf.comp (σ₁ y) ht.differentiableAt).hasFDerivAt
  have hValid : HasFDerivAt μ (fderiv ℝ μ (σ₂ (C y))) (flow (τ y,σ₁ y)) := h0 ▸ (hmD y hy).hasFDerivAt
  have hzAt := actual_section_zero_germ μ flow s₁ u₁ p₁ h₁ y (hTargets y hy).1
  have heq := ((hμ y hy).comp_tendsto hd₁.continuousAt).trans hzAt
  have hz := (hValid.comp y (hFix.comp y hd₁.hasFDerivAt)).unique
    ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq heq)
  have hr (v : Eta) : af ![X,B (R v)] = 0 :=
    (hHam y hy (B (R v))).trans (congrArg (fun f : Eta →L[ℝ] ℝ ↦ f v) hz)
  apply ContinuousAlternatingMap.ext
  intro z
  have hz' : z = ![z 0,z 1] := by funext j; fin_cases j <;> rfl
  let v := z 0
  let v' := z 1
  have hp (A : Eta →L[ℝ] Amb) : (fun i : Fin 2 ↦ A (![v,v'] i)) = ![A v,A v'] := by
    funext i
    fin_cases i <;> rfl
  have hh : w (σ₁ y) ![R v,R v'] = af ![B (R v),B (R v')] := by
    have hEq := congrArg (fun a : Two 4 ↦ a ![R v,R v']) (hInv y hy).symm
    have heval : (fun i : Fin 2 ↦ B (![R v,R v'] i)) = ![B (R v),B (R v')] := by
      funext i
      fin_cases i <;> rfl
    exact hEq.trans (congrArg af heval)
  change w (σ₁ y) (fun i : Fin 2 ↦ R (z i)) =
    af (fun i : Fin 2 ↦ fderiv ℝ σ₂ (C y) (fderiv ℝ C y (z i)))
  rw [hz', hp R]
  have hP2 : (fun i : Fin 2 ↦ fderiv ℝ σ₂ (C y) (fderiv ℝ C y (![v,v'] i))) =
      ![fderiv ℝ σ₂ (C y) (fderiv ℝ C y v),fderiv ℝ σ₂ (C y) (fderiv ℝ C y v')] := by
    funext i
    fin_cases i <;> rfl
  change w (σ₁ y) ![R v,R v'] =
    af (fun i : Fin 2 ↦ fderiv ℝ σ₂ (C y) (fderiv ℝ C y (![v,v'] i)))
  rw [hP2]
  rw [hj v,hj v']
  exact hh.trans (remove_vertical_terms af X (B (R v)) (B (R v'))
    (fderiv ℝ τ y v) (fderiv ℝ τ y v') (hr v) (hr v')).symm

#print axioms actual_varying_reduced_overlap
end CannasHarness.Ch23CircleVaryingReducedOverlap
