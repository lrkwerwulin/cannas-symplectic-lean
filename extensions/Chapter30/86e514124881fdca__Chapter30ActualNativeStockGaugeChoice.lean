import CannasHarness.Chapter30ActualBookLocalPhaseLog

/-! Independence of the actual integral circle lift defect
under continuous relative gauges on a common open refinement.
The further lifted refinement and the correcting locally
constant integer cochain are genuinely constructed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle
universe u
variable {E : Type*} {B : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B]

theorem book_native_stock_gauge_refinement_relation
    (C D : BookNativeCechOpenCover B) (a : BookCechSmoothCircleLifts (E:=E) C.opens)
    (b : BookCechSmoothCircleLifts (E:=E) D.opens)
    (W : BookNativeCechOpenCover B) (r : W.Index→C.Index) (s : W.Index→D.Index)
    (hr : ∀ i,W.opens i⊆C.opens (r i)) (hs : ∀ i,W.opens i⊆D.opens (s i))
    (g : W.Index→B→Circle) (hg : ∀ i,ContinuousOn (g i) (W.opens i))
    (hGauge : ∀ i j x,x∈W.opens i → x∈W.opens j →
      b.phase (s i) (s j) x * g i x=g j x * a.phase (r i) (r j) x) :
    (bookNativeStockChernPresentation C a).Rel (bookNativeStockChernPresentation D b) := by
  classical
  let p (x : B) := Classical.choose (W.covers x)
  have hp (x : B) : x∈W.opens (p x) := Classical.choose_spec (W.covers x)
  have hLoc (x : B) := book_native_phase_exists_local_log (W.opens (p x))
    (W.open_opens (p x)) (g (p x)) (hg (p x)) x (hp x)
  choose V hV hPoint hSub ℓ hℓ hLift using hLoc
  let T : BookNativeCechOpenCover B := ⟨B,V,hV,fun x => ⟨x,hPoint x⟩⟩
  let r' : B→C.Index := fun x => r (p x)
  let s' : B→D.Index := fun x => s (p x)
  have hC (i : B) : V i⊆C.opens (r' i) := (hSub i).trans (hr (p i))
  have hD (i : B) : V i⊆D.opens (s' i) := (hSub i).trans (hs (p i))
  let f (i j : B) (x : B) : ℝ :=
    b.logs (s' i) (s' j) x-a.logs (r' i) (r' j) x-(ℓ j x-ℓ i x)
  have hf (i j : B) : ContinuousOn (f i j) (V i ∩ V j) := by
    exact (((b.logContinuous (s' i) (s' j)).mono (fun _ h => ⟨hD i h.1,hD j h.2⟩)).sub
      ((a.logContinuous (r' i) (r' j)).mono (fun _ h => ⟨hC i h.1,hC j h.2⟩))).sub
      (((hℓ j).mono inter_subset_right).sub ((hℓ i).mono inter_subset_left))
  have hK (i j : B) (x : B) (hx : x∈V i∩V j) : actualBookCircleExp (f i j x)=1 := by
    let A := a.logs (r' i) (r' j) x
    let D' := b.logs (s' i) (s' j) x
    have hsum : f i j x+(A+ℓ j x)=D'+ℓ i x := by dsimp [f,A,D']; abel
    have hh : actualBookCircleExp (f i j x)*actualBookCircleExp (A+ℓ j x)=
        1*actualBookCircleExp (A+ℓ j x) := by
      rw [←actual_book_circle_exp_add,hsum,one_mul,actual_book_circle_exp_add,actual_book_circle_exp_add]
      change actualBookCircleExp (b.logs (s' i) (s' j) x)*actualBookCircleExp (ℓ i x)=
        actualBookCircleExp (a.logs (r' i) (r' j) x)*actualBookCircleExp (ℓ j x)
      rw [b.lift (s' i) (s' j) x (hD i hx.1) (hD j hx.2),
        a.lift (r' i) (r' j) x (hC i hx.1) (hC j hx.2),hLift i x hx.1,hLift j x hx.2]
      exact (hGauge (p i) (p j) x (hSub i hx.1) (hSub j hx.2)).trans (mul_comm _ _)
    exact mul_right_cancel hh
  have hInt (i j : B) := book_native_period_kernel_locally_constant_integer (V i∩V j)
    ((hV i).inter (hV j)) (f i j) (hf i j) (hK i j)
  choose z hz hzLC using hInt
  refine ⟨T,r',s',hC,hD,z,fun i j x hi hj => hzLC i j x ⟨hi,hj⟩,?_⟩
  intro i j k x hi hj hk
  change b.intDefect (s' i) (s' j) (s' k) x-a.intDefect (r' i) (r' j) (r' k) x=
    z j k x-z i k x+z i j x
  have hCast : (b.intDefect (s' i) (s' j) (s' k) x:ℝ)-(a.intDefect (r' i) (r' j) (r' k) x:ℝ)=
      (z j k x:ℝ)-(z i k x:ℝ)+(z i j x:ℝ) := by
    rw [b.intDefect_cast _ _ _ x (hD i hi) (hD j hj) (hD k hk),
      a.intDefect_cast _ _ _ x (hC i hi) (hC j hj) (hC k hk),
      hz j k x ⟨hj,hk⟩,hz i k x ⟨hi,hk⟩,hz i j x ⟨hi,hj⟩]
    dsimp [bookCechDeltaOne,f]
    abel
  exact_mod_cast hCast

theorem book_native_stock_covered_chern_independent_of_lifts
    (C : BookNativeCechOpenCover B) (a b : BookCechSmoothCircleLifts (E:=E) C.opens)
    (h : ∀ i j x,x∈C.opens i → x∈C.opens j → a.phase i j x=b.phase i j x) :
    bookNativeStockChernCoveredClass C a=bookNativeStockChernCoveredClass C b := by
  apply Quot.sound
  exact book_native_stock_gauge_refinement_relation C C a b C id id
    (fun _ => Subset.rfl) (fun _ => Subset.rfl) (fun _ _ => 1) (fun _ => continuousOn_const)
    (fun i j x hi hj => by simp [h i j x hi hj])

/-- Genuine independence for two lifted covers of the same
free circle bundle. The relative phase is constructed from
the actual continuous fibre-coordinate map and the other
section. Its local lifts and the integral coboundary are
consequences, not additional hypotheses. -/
theorem book_native_stock_covered_chern_independent_of_sections
    {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace P] [ChartedSpace F P]
    (π : P→B) (act : SmoothAction StockCircleModel Circle F P)
    (hFree : ∀ p g h,act.action g p=act.action h p → g=h)
    (C D : BookNativeCechOpenCover B)
    (a : BookCechSmoothCircleLifts (E:=E) C.opens) (b : BookCechSmoothCircleLifts (E:=E) D.opens)
    (v : C.Index→B→P) (w : D.Index→B→P)
    (hProj : ∀ j x,x∈D.opens j → π (w j x)=x)
    (hw : ∀ j,ContinuousOn (w j) (D.opens j))
    (hA : ∀ i j x,x∈C.opens i → x∈C.opens j → v j x=act.action (a.phase i j x) (v i x))
    (hB : ∀ i j x,x∈D.opens i → x∈D.opens j → w j x=act.action (b.phase i j x) (w i x))
    (coord : C.Index→P→Circle)
    (hCoord : ∀ i,ContinuousOn (coord i) (π ⁻¹' C.opens i))
    (hRev : ∀ i p,π p∈C.opens i → act.action (coord i p) (v i (π p))=p) :
    bookNativeStockChernCoveredClass C a=bookNativeStockChernCoveredClass D b := by
  let W : BookNativeCechOpenCover B :=
    ⟨C.Index×D.Index,fun i => C.opens i.1∩D.opens i.2,
      fun i => (C.open_opens i.1).inter (D.open_opens i.2),fun x => by
        obtain ⟨i,hi⟩ := C.covers x
        obtain ⟨j,hj⟩ := D.covers x
        exact ⟨(i,j),hi,hj⟩⟩
  let q : W.Index→B→Circle := fun i x => coord i.1 (w i.2 x)
  have hq (i : W.Index) : ContinuousOn (q i) (W.opens i) := by
    apply (hCoord i.1).comp ((hw i.2).mono inter_subset_right)
    intro x hx
    change π (w i.2 x)∈C.opens i.1
    rw [hProj i.2 x hx.2]
    exact hx.1
  have hqA (i : W.Index) (x : B) (hx : x∈W.opens i) :
      act.action (q i x) (v i.1 x)=w i.2 x := by
    have ho := hRev i.1 (w i.2 x) (by rw [hProj i.2 x hx.2]; exact hx.1)
    rw [hProj i.2 x hx.2] at ho
    exact ho
  apply Quot.sound
  apply book_native_stock_gauge_refinement_relation C D a b W Prod.fst Prod.snd
    (fun _ => inter_subset_left) (fun _ => inter_subset_right) q hq
  intro i j x hi hj
  apply hFree (v i.1 x)
  rw [act.mul,act.mul,hqA i x hi,←hA i.1 j.1 x hi.1 hj.1,hqA j x hj]
  exact (hB i.2 j.2 x hi.2 hj.2).symm

#print axioms book_native_stock_gauge_refinement_relation
#print axioms book_native_stock_covered_chern_independent_of_lifts
#print axioms book_native_stock_covered_chern_independent_of_sections
end CannasHarness.Smooth.Ch30NativeChern
