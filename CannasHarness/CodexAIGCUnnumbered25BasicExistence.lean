import CannasHarness.CodexAIGCUnnumbered25BasicDescent
import CannasHarness.CodexAIGCUnnumbered25GaugeAction

/-! Cannas da Silva §25.3 PDF166:b009: actual pointwise basic descent
and agreement with any smooth principal section. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter

namespace CannasHarness.Smooth.Ch25BasicDescent

open Ch25InvariantWedge Ch25GaugeAction
variable {D G E P F B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ,E) ∞ P]
  [TopologicalSpace B] [ChartedSpace F B]
  {ψ : SmoothAction D G E P} {π : P → B}

omit [FiniteDimensional ℝ E] in
private theorem twoEval_swap (A : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    A ![v,u] = -A ![u,v] := by
  have h := A.toAlternatingMap.map_swap ![u,v] (show (0 : Fin 2) ≠ 1 by decide)
  have he : (![u,v] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![v,u] := by
    funext i
    fin_cases i <;> rfl
  change A (![u,v] ∘ Equiv.swap 0 1) = -A ![u,v] at h
  rw [he] at h
  exact h

omit [FiniteDimensional ℝ E] in
private theorem twoEval_add (A : E [⋀^Fin 2]→L[ℝ] ℝ) (u w v : E) :
    A ![u+w,v] = A ![u,v] + A ![w,v] := by
  have h := A.toAlternatingMap.map_update_add ![u,v] 0 u w
  have he (x : E) : Function.update (![u,v] : Fin 2 → E) 0 x = ![x,v] := by
    funext i
    fin_cases i <;> simp
  change A (Function.update ![u,v] 0 (u+w)) =
    A (Function.update ![u,v] 0 u) + A (Function.update ![u,v] 0 w) at h
  simpa only [he] using h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ P] in
private theorem twoEval_congr_lifts {η : Form E P 2}
    (hh : ∀ (p : P) (u v : E), u ∈ verticalSpace (F := F) π p → Form.eval₂ η p u v = 0)
    (p : P) (u u' v v' : E)
    (hu : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p u = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p u')
    (hv : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p v = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p v') :
    Form.eval₂ η p u v = Form.eval₂ η p u' v' := by
  let A : E [⋀^Fin 2]→L[ℝ] ℝ := η p
  let L : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p
  have hleft (a b c : E)
      (hab : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p a = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p b) :
      A ![a,c] = A ![b,c] := by
    change L a = L b at hab
    have hb : a - b ∈ verticalSpace (F := F) π p := by
      change L (a-b) = 0
      rw [map_sub, hab, sub_self]
    have hz : A ![a-b,c] = 0 := hh p (a-b) c hb
    have H := twoEval_add A (a-b) b c
    rwa [sub_add_cancel, hz, zero_add] at H
  change A ![u,v] = A ![u',v']
  calc
    _ = A ![u',v] := hleft u u' v hu
    _ = -A ![v,u'] := twoEval_swap _ _ _
    _ = -A ![v',u'] := congrArg Neg.neg (hleft v v' u' hv)
    _ = _ := (twoEval_swap _ _ _).symm

private theorem twoEval_pullback
    {X Y A C : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace A] [ChartedSpace X A] [TopologicalSpace C] [ChartedSpace Y C]
    {η : Form Y C 2} (s : A → C) (y : A) (u v : X) :
    Form.eval₂ (Form.pullback (E := X) s η) y u v =
      Form.eval₂ η (s y) (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,Y) s y u)
        (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,Y) s y v) := by
  unfold Form.eval₂ Form.pullback
  change η (s y) ((mfderiv 𝓘(ℝ,X) 𝓘(ℝ,Y) s y) ∘ ![u,v]) = _
  congr 1
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ P] in
private theorem section_dπ_ds (h : IsPrincipalBundle (F := F) ψ π)
    {U : Set B} {s : B → P} (hU : IsOpen U)
    (hsm : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U)
    (hπs : ∀ y ∈ U, π (s y) = y) {y : B} (hy : y ∈ U) (v : F) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π (s y) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) s y v) = v := by
  have he : (π ∘ s) =ᶠ[𝓝 y] id := Filter.eventuallyEq_of_mem (hU.mem_nhds hy) hπs
  have hs := ((hsm y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hD := (mfderiv_comp y (h.projection_smooth.mdifferentiableAt (by simp)) hs).symm.trans
    ((he.mfderiv_eq (I := 𝓘(ℝ,F)) (I' := 𝓘(ℝ,F))).trans mfderiv_id)
  exact congrArg (fun L : F →L[ℝ] F ↦ L v) hD

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ P] in
private theorem isBasic_eval_eq_section (h : IsPrincipalBundle (F := F) ψ π)
    {η : Form E P 2} (hη : IsBasicTwoForm (F := F) ψ π η)
    {U : Set B} {s : B → P} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U) (hπs : ∀ y ∈ U, π (s y) = y)
    (p : P) (hp : π p ∈ U) (u v : E) :
    Form.eval₂ η p u v = Form.eval₂ (Form.pullback (E := F) s η) (π p)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p v) := by
  have hmem : s (π p) ∈ ψ.orbit p := by
    rw [← h.fibers p]
    exact hπs (π p) hp
  obtain ⟨g,hg⟩ := hmem
  change ψ.action g p = s (π p) at hg
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
  have hpres (x : P) : π (ψ.action g x) = π x := by
    have hx : ψ.action g x ∈ ψ.orbit x := ⟨g,rfl⟩
    rw [← h.fibers x] at hx
    exact hx
  have hcomm (w : E) : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π (s (π p)) (L w) =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p w := by
    have H := mfderiv_comp p (h.projection_smooth.mdifferentiableAt (by simp))
      ((action_map_contMDiff ψ g).mdifferentiableAt (by simp))
    rw [show π ∘ ψ.action g = π from funext hpres, hg] at H
    exact (congrArg (fun K : E →L[ℝ] F ↦ K w) H).symm
  have hInv : Form.eval₂ η p u v = Form.eval₂ η (s (π p)) (L u) (L v) := by
    have H := congrArg (fun ζ : Form E P 2 ↦ Form.eval₂ ζ p u v) (hη.2.2 g)
    change η (ψ.action g p) (fun i ↦ L (![u,v] i)) = η p ![u,v] at H
    have he : (fun i ↦ L (![u,v] i)) = ![L u,L v] := by
      funext i
      fin_cases i <;> rfl
    rw [he] at H
    have hge := congrArg (fun x : P ↦ Form.eval₂ η x (L u) (L v)) hg
    exact H.symm.trans hge
  rw [hInv, twoEval_pullback]
  exact twoEval_congr_lifts hη.2.1 _ _ _ _ _
    ((hcomm u).trans (section_dπ_ds h hU hs hπs hp _).symm)
    ((hcomm v).trans (section_dπ_ds h hU hs hπs hp _).symm)

private theorem twoForm_eq_of_eval {A C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace C] [ChartedSpace A C]
    (η θ : Form A C 2) (p : C) (h : ∀ u v : A, Form.eval₂ η p u v = Form.eval₂ θ p u v) :
    η p = θ p := by
  apply ContinuousAlternatingMap.ext
  intro w
  have he : (![w 0, w 1] : Fin 2 → A) = w := by
    funext i
    fin_cases i <;> rfl
  let A₁ : A [⋀^Fin 2]→L[ℝ] ℝ := η p
  let A₂ : A [⋀^Fin 2]→L[ℝ] ℝ := θ p
  have H := h (w 0) (w 1)
  change A₁ ![w 0,w 1] = A₂ ![w 0,w 1] at H
  rw [he] at H
  exact H

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ P] in
/-- The local pullbacks of a basic form agree on every pair of overlapping
smooth principal sections. This is equality of genuine alternating tensors. -/
theorem basicSectionPullbacks_agree (h : IsPrincipalBundle (F := F) ψ π)
    {η : Form E P 2} (hη : IsBasicTwoForm (F := F) ψ π η)
    {U V : Set B} {s t : B → P} (hU : IsOpen U) (hV : IsOpen V)
    (hs : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U) (ht : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ t V)
    (hπs : ∀ y ∈ U, π (s y) = y) (hπt : ∀ y ∈ V, π (t y) = y)
    {y : B} (hyU : y ∈ U) (hyV : y ∈ V) :
    (Form.pullback (E := F) s η) y = (Form.pullback (E := F) t η) y := by
  apply twoForm_eq_of_eval
  intro u v
  let ds : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) s y
  rw [twoEval_pullback]
  have hY : π (s y) ∈ V := by rw [hπs y hyU]; exact hyV
  have H := isBasic_eval_eq_section h hη hV ht hπt (s y) hY (ds u) (ds v)
  let dπ : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π (s y)
  let θ : Form F B 2 := Form.pullback (E := F) t η
  change Form.eval₂ η (s y) (ds u) (ds v) =
    Form.eval₂ θ (π (s y)) (dπ (ds u)) (dπ (ds v)) at H
  have hu : dπ (ds u) = u := section_dπ_ds h hU hs hπs hyU u
  have hv : dπ (ds v) = v := section_dπ_ds h hU hs hπs hyU v
  rw [hu, hv, hπs y hyU] at H
  exact H

/-- Existence of the actual descended alternating tensor field.  Its
local representatives are the pullbacks along every smooth principal
section, not merely along the sections used in the choice construction. -/
theorem basicTwoForm_exists_descendedField (h : IsPrincipalBundle (F := F) ψ π)
    {η : Form E P 2} (hη : IsBasicTwoForm (F := F) ψ π η) :
    ∃ β : Form F B 2, Form.pullback (E := E) π β = η ∧
      ∀ (U : Set B) (s : B → P), IsOpen U →
        ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U →
        (∀ y ∈ U, π (s y) = y) →
        ∀ y ∈ U, β y = (Form.pullback (E := F) s η) y := by
  choose U s hU hm hs hπs using h.exists_localSmoothSection
  let β : Form F B 2 := fun y ↦ (Form.pullback (E := F) (s y) η) y
  refine ⟨β, ?_, ?_⟩
  · funext p
    apply twoForm_eq_of_eval
    intro u v
    have hh := isBasic_eval_eq_section h hη (hU (π p)) (hs (π p)) (hπs (π p)) p (hm (π p)) u v
    exact ((twoEval_pullback π p u v).trans hh.symm)
  · intro V t hV ht hπt y hy
    exact basicSectionPullbacks_agree h hη (hU y) hV (hs y) ht (hπs y) hπt (hm y) hy

#print axioms basicSectionPullbacks_agree
#print axioms basicTwoForm_exists_descendedField

end CannasHarness.Smooth.Ch25BasicDescent
