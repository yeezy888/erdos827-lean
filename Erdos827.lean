/-
Copyright (c) 2026 Zi Ye and Weiqi Tao. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Zi Ye, Weiqi Tao
AI assistance: OpenAI Codex (GPT-6). See README.md for scope.
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Five points with distinct triangle circumradii

A self-contained proof of the general-plane bound 58 in Lean 4.31.0
with mathlib v4.31.0. No project-specific imports are needed.

Main results
* `Erdos827.rainbow58` -- for any edgewise two-bounded colouring of triples.
* `Erdos827.Plane.plane58` -- the coordinate statement for finite subsets
  of the real plane in general position. The variable r in On is a squared
  radius, and the conclusion includes existence and uniqueness of circles.

The separate six-point calculation for the stronger bound is not used.
-/

open Finset
open scoped Classical
noncomputable section

/-! ## Counting -/

/-!
Combinatorial part of the 58-point bound.  A colour of a triple
may occur on at most two triples through any prescribed pair.
-/

namespace Erdos827

variable {α β γ : Type*} [DecidableEq α]
abbrev Family (α : Type*) := Finset (Finset α)

def Rainbow (c : Finset α → γ) (s : Finset α) : Prop :=
  Set.InjOn c ↑(s.powersetCard 3)

def Fiber (v : Finset α) (c : Finset α → γ) (e : Finset α) (r : γ) : Family α :=
  (v.powersetCard 3).filter fun t => e ⊆ t ∧ c t = r

def TwoBound (v : Finset α) (c : Finset α → γ) : Prop :=
  ∀ e ∈ v.powersetCard 2, ∀ r, #(Fiber v c e r) ≤ 2

def Bad (v : Finset α) (c : Finset α → γ) : Family α :=
  (v.powersetCard 4).filter fun q => ¬ Rainbow c q

def Hit (c : Finset α → γ) (s t : Finset α) : Prop :=
  t ∈ s.powersetCard 3 ∧ ∃ u ∈ s.powersetCard 3, t ≠ u ∧ c t = c u

def up (b : Family α) (t : Finset α) : Family α :=
  b.filter (t ⊆ ·)

def down (b : Family α) (f : Finset α) : Family α :=
  b.filter (· ⊆ f)

@[simp] lemma mem_up {b : Family α} {q t : Finset α} :
    q ∈ up b t ↔ q ∈ b ∧ t ⊆ q := mem_filter
@[simp] lemma mem_down {b : Family α} {q f : Finset α} :
    q ∈ down b f ↔ q ∈ b ∧ q ⊆ f := mem_filter
omit [DecidableEq α] in
@[simp] lemma mem_bad {v q : Finset α} {c : Finset α → γ} :
    q ∈ Bad v c ↔ q ∈ v.powersetCard 4 ∧ ¬ Rainbow c q := mem_filter
@[simp] lemma mem_fiber {v e t : Finset α} {c : Finset α → γ} {r : γ} :
    t ∈ Fiber v c e r ↔ t ∈ v.powersetCard 3 ∧ e ⊆ t ∧ c t = r := mem_filter

omit [DecidableEq α] in
lemma flipSum (s : Finset α) (t : Finset β) (r : α → β → Prop)
    [∀ a b, Decidable (r a b)] :
    (∑ a ∈ s, #(t.filter (r a))) = ∑ b ∈ t, #(s.filter (fun a => r a b)) :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r

omit [DecidableEq α] in
lemma sandwich (s : Finset α) (t : Finset β) (r : α → β → Prop)
    [∀ a b, Decidable (r a b)] {m n : ℕ}
    (h₁ : ∀ a ∈ s, m ≤ #(t.filter (r a)))
    (h₂ : ∀ b ∈ t, #(s.filter (fun a => r a b)) ≤ n) :
    #s * m ≤ #t * n :=
  card_mul_le_card_mul r h₁ h₂

lemma card_down_powerset {v q : Finset α} (hq : q ⊆ v) (i : ℕ) :
    down (v.powersetCard i) q = q.powersetCard i := by
  ext u
  simp only [mem_down, mem_powersetCard]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hq, h.2⟩, h.1⟩⟩

omit [DecidableEq α] in
lemma two_hits {c : Finset α → γ} {f v : Finset α} (hfv : f ⊆ v)
    (hf : ¬ Rainbow c f) :
    2 ≤ #((v.powersetCard 3).filter (Hit c f)) := by
  apply one_lt_card.mpr
  unfold Rainbow Set.InjOn at hf
  push Not at hf
  obtain ⟨t, ht, u, hu, hcol, hne⟩ := hf
  exact ⟨t, mem_filter.mpr ⟨powersetCard_mono hfv ht, ht, u, hu, hne, hcol⟩,
    u, mem_filter.mpr ⟨powersetCard_mono hfv hu, hu, t, ht, hne.symm, hcol.symm⟩, hne⟩

lemma union_exact {n : ℕ} {a b s : Finset α}
    (ha : a ∈ s.powersetCard n) (hb : b ∈ s.powersetCard n)
    (hne : a ≠ b) (hs : #s = n+1) :
    a ∪ b = s ∧ #(a ∩ b) + 1 = n := by
  obtain ⟨has, hac⟩ := mem_powersetCard.mp ha
  obtain ⟨hbs, hbc⟩ := mem_powersetCard.mp hb
  have hlt : #a < #(a ∪ b) := by
    by_contra! hc
    have heq := eq_of_subset_of_card_le (subset_union_left (s₁:=a) (s₂:=b)) hc
    exact hne (eq_of_subset_of_card_le (show b ⊆ a by
      rw [heq]; exact subset_union_right) (by omega)).symm
  have hU := eq_of_subset_of_card_le (union_subset has hbs) (by omega)
  have hI := card_union_add_card_inter a b
  rw [hU] at hI
  exact ⟨hU, by omega⟩

end Erdos827

/-! ## Collisions -/

namespace Erdos827

variable {α γ : Type*} [DecidableEq α]

/-- At most one alternative triple of a fixed colour above a fixed edge. -/
lemma fiber_step {v e t : Finset α} {c : Finset α → γ}
    (hb : TwoBound v c) (he : e ∈ t.powersetCard 2) (ht : t ∈ v.powersetCard 3) :
    #((Fiber v c e (c t)).erase t) ≤ 1 := by
  have het := (mem_powersetCard.mp he).1
  have bound := hb e (powersetCard_mono (mem_powersetCard.mp ht).1 he) (c t)
  rw [card_erase_of_mem (mem_fiber.mpr ⟨ht, het, rfl⟩)]
  omega

/-- There are at most three 4-sets on which t is part of a collision. -/
lemma hit_quads {v t : Finset α} {c : Finset α → γ} (hb : TwoBound v c)
    (ht : t ∈ v.powersetCard 3) :
    #((Bad v c).filter fun q => Hit c q t) ≤ 3 := by
  let A (e : Finset α) := ((Fiber v c e (c t)).erase t).image (fun u => t ∪ u)
  have hsub : ((Bad v c).filter fun q => Hit c q t) ⊆ (t.powersetCard 2).biUnion A := by
    intro q hq
    obtain ⟨hq, htq, u, huq, hne, hcol⟩ := mem_filter.mp hq
    obtain ⟨hqv, hqc⟩ := mem_powersetCard.mp (mem_bad.mp hq).1
    obtain ⟨hU,hI⟩ := union_exact htq huq hne hqc
    apply mem_biUnion.mpr
    refine ⟨t ∩ u, mem_powersetCard.mpr ⟨inter_subset_left, by omega⟩, ?_⟩
    exact mem_image.mpr ⟨u, mem_erase.mpr ⟨hne.symm,
      mem_fiber.mpr ⟨powersetCard_mono hqv huq, inter_subset_right, hcol.symm⟩⟩, hU⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ e ∈ t.powersetCard 2, #(A e) := card_biUnion_le
    _ ≤ ∑ _ ∈ t.powersetCard 2, 1 := sum_le_sum fun e he =>
      card_image_le.trans (fiber_step hb he ht)
    _ = 3 := by simp [(mem_powersetCard.mp ht).2]

lemma bad_bound {v : Finset α} {c : Finset α → γ} (hb : TwoBound v c) :
    #(Bad v c) * 2 ≤ #(v.powersetCard 3) * 3 := by
  apply sandwich _ _ (Hit c)
  · intro q hq
    exact two_hits (mem_powersetCard.mp (mem_bad.mp hq).1).1 (mem_bad.mp hq).2
  · exact fun t ht => hit_quads hb ht

def Clean (v : Finset α) (c : Finset α → γ) : Family α :=
  (v.powersetCard 5).filter fun f => down (Bad v c) f = ∅

lemma clean_union {v f t u : Finset α} {c : Finset α → γ}
    (hf : f ∈ Clean v c) (ht : t ∈ f.powersetCard 3)
    (hu : u ∈ f.powersetCard 3) (hne : t ≠ u) (heq : c t = c u) :
    t ∪ u = f ∧ #(t ∩ u) = 1 := by
  obtain ⟨hf, hempty⟩ := mem_filter.mp hf
  obtain ⟨hfv, hfc⟩ := mem_powersetCard.mp hf
  obtain ⟨htf, htc⟩ := mem_powersetCard.mp ht
  obtain ⟨huf, huc⟩ := mem_powersetCard.mp hu
  have hsub := union_subset htf huf
  have hgt : #t < #(t ∪ u) := by
    by_contra! h
    have hh := eq_of_subset_of_card_le (subset_union_left (s₁:=t) (s₂:=u)) h
    exact hne (eq_of_subset_of_card_le (show u ⊆ t by
      rw [hh]; exact subset_union_right) (by omega)).symm
  have h4 : #(t ∪ u) ≠ 4 := by
    intro h4
    have hbad : t ∪ u ∈ Bad v c := by
      refine mem_bad.mpr ⟨mem_powersetCard.mpr ⟨hsub.trans hfv, h4⟩, fun hr => ?_⟩
      exact hne (hr (mem_powersetCard.mpr ⟨subset_union_left, htc⟩)
        (mem_powersetCard.mpr ⟨subset_union_right, huc⟩) heq)
    have : t ∪ u ∈ down (Bad v c) f := mem_down.mpr ⟨hbad, hsub⟩
    rw [hempty] at this
    exact notMem_empty _ this
  have hU := eq_of_subset_of_card_le hsub (by omega)
  have hI := card_union_add_card_inter t u
  rw [hU] at hI
  exact ⟨hU, by omega⟩

def Good (v : Finset α) (c : Finset α → γ) : Family α :=
  v.powersetCard 4 \ Bad v c

def AtTriple (v : Finset α) (c : Finset α → γ) (t : Finset α) : Family α :=
  (Clean v c).filter fun f => Hit c f t

lemma six_per_extension {v q t : Finset α} {c : Finset α → γ} (hb : TwoBound v c)
    (ht : t ∈ v.powersetCard 3) (hq : q ∈ up (Good v c) t) :
    #(up (AtTriple v c t) q) ≤ 6 := by
  obtain ⟨hq, htq⟩ := mem_up.mp hq
  obtain ⟨hqv, hqc⟩ := mem_powersetCard.mp (mem_sdiff.mp hq).1
  obtain ⟨_, htc⟩ := mem_powersetCard.mp ht
  have hdiff : #(q \ t) = 1 := by rw [card_sdiff_of_subset htq, hqc, htc]
  obtain ⟨x,hx⟩ := card_eq_one.mp hdiff
  have hx' : x ∈ q \ t := hx.symm ▸ mem_singleton_self x
  obtain ⟨hxq,hxt⟩ := mem_sdiff.mp hx'
  let A (a : α) := (Fiber v c {x, a} (c t)).image (fun u => t ∪ u)
  have hsub : up (AtTriple v c t) q ⊆ t.biUnion A := by
    intro f hf
    obtain ⟨hf,hqf⟩ := mem_up.mp hf
    obtain ⟨hf,htf,u,huf,hne,hcol⟩ := mem_filter.mp hf
    have hfv := (mem_powersetCard.mp (mem_filter.mp hf).1).1
    obtain ⟨hU,hI⟩ := clean_union hf htf huf hne hcol
    obtain ⟨a, ha⟩ := card_eq_one.mp hI
    have ha' : a ∈ t ∩ u := ha.symm ▸ mem_singleton_self a
    obtain ⟨hat,hau⟩ := mem_inter.mp ha'
    have hxu : x ∈ u :=
      (mem_union.mp (show x ∈ t ∪ u by rw [hU]; exact hqf hxq)).resolve_left hxt
    refine mem_biUnion.mpr ⟨a, hat, mem_image.mpr ⟨u, ?_, hU⟩⟩
    exact mem_fiber.mpr ⟨powersetCard_mono hfv huf, by simp [insert_subset_iff, hxu, hau], hcol.symm⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ a ∈ t, #(A a) := card_biUnion_le
    _ ≤ ∑ _ ∈ t, 2 := by
      refine sum_le_sum fun a ha => card_image_le.trans (hb {x,a} ?_ (c t))
      have hvx := hqv hxq
      have hva := hqv (htq ha)
      have hne : x ≠ a := fun e => hxt (e ▸ ha)
      simp [mem_powersetCard, insert_subset_iff, hvx, hva, hne]
    _ = 6 := by simp [htc]

lemma two_per_five {v t f : Finset α} {c : Finset α → γ}
    (hf : f ∈ AtTriple v c t) :
    2 ≤ #(down (up (Good v c) t) f) := by
  obtain ⟨hclean,ht,_⟩ := mem_filter.mp hf
  obtain ⟨hf,hempty⟩ := mem_filter.mp hclean
  obtain ⟨hfv,hfc⟩ := mem_powersetCard.mp hf
  obtain ⟨htf,htc⟩ := mem_powersetCard.mp ht
  have hsub : up (f.powersetCard 4) t ⊆ down (up (Good v c) t) f := by
    intro q hq
    obtain ⟨hq,htq⟩ := mem_up.mp hq
    have hqf := (mem_powersetCard.mp hq).1
    refine mem_down.mpr ⟨mem_up.mpr ⟨mem_sdiff.mpr ⟨powersetCard_mono hfv hq, ?_⟩, htq⟩, hqf⟩
    intro hbad
    have : q ∈ down (Bad v c) f := mem_down.mpr ⟨hbad, hqf⟩
    rw [hempty] at this
    exact notMem_empty _ this
  refine le_trans ?_ (card_le_card hsub)
  rw [up, card_filter_powersetCard_subset _ _ _ htf (by omega), hfc, htc]
  decide

lemma bound_at_triple {v t : Finset α} {c : Finset α → γ}
    (hb : TwoBound v c) (ht : t ∈ v.powersetCard 3) :
    #(AtTriple v c t) ≤ 3 * #(up (Good v c) t) := by
  have hc := sandwich (AtTriple v c t) (up (Good v c) t) (fun f q => q ⊆ f)
    (m:=2) (n:=6) (fun _ hf => two_per_five hf) (fun _ hq => six_per_extension hb ht hq)
  omega

lemma clean_bound {v : Finset α} {c : Finset α → γ} (hb : TwoBound v c)
    (hall : ∀ f ∈ v.powersetCard 5, ¬ Rainbow c f) :
    2 * #(Clean v c) ≤ 3 * ∑ t ∈ v.powersetCard 3, #(up (Good v c) t) := by
  calc
    _ = ∑ _ ∈ Clean v c, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ f ∈ Clean v c, #((v.powersetCard 3).filter (Hit c f)) := by
      refine sum_le_sum fun f hf => ?_
      have hv := (mem_filter.mp hf).1
      exact two_hits (mem_powersetCard.mp hv).1 (hall f hv)
    _ = ∑ t ∈ v.powersetCard 3, #(AtTriple v c t) := flipSum _ _ (Hit c)
    _ ≤ ∑ t ∈ v.powersetCard 3, 3 * #(up (Good v c) t) :=
      sum_le_sum fun _ ht => bound_at_triple hb ht
    _ = _ := (mul_sum _ _ _).symm

end Erdos827

/-! ## Overcount -/

namespace Erdos827

variable {α γ : Type*} [DecidableEq α]

/- Double count with the middle object incident to two members of b. -/
omit [DecidableEq α] in
lemma filter_sq {β : Type*} (s : Finset α) (b : Finset β) (r : α → β → Prop)
    [∀ x y, Decidable (r x y)] :
    (∑ x ∈ s, #(b.filter (r x)) ^ 2) =
      ∑ p ∈ b, ∑ q ∈ b, #(s.filter fun x => r x p ∧ r x q) := by
  calc
    _ = ∑ x ∈ s, ∑ p ∈ b, ∑ q ∈ b, if r x p ∧ r x q then (1 : ℕ) else 0 := by
      refine sum_congr rfl fun x _ => ?_
      have he : ∀ p, (∑ q ∈ b, if r x p ∧ r x q then (1 : ℕ) else 0) =
          if r x p then #(b.filter (r x)) else 0 := by
        intro p
        by_cases h : r x p
        · simp only [h, true_and, if_true]
          rw [← sum_filter]
          simp
        · simp [h]
      simp_rw [he]
      rw [← sum_filter]
      simp [sq]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_filter]
      simp

lemma total_degree {v : Finset α} {b : Family α} (hs : b ⊆ v.powersetCard 4) :
    ∑ t ∈ v.powersetCard 3, #(up b t) = #b * 4 := by
  rw [show (∑ t ∈ v.powersetCard 3, #(up b t)) = ∑ q ∈ b, #(down (v.powersetCard 3) q)
    from flipSum _ _ (fun t q => t ⊆ q)]
  apply sum_const_nat
  intro q hq
  obtain ⟨hqv,hqc⟩ := mem_powersetCard.mp (hs hq)
  rw [card_down_powerset hqv, card_powersetCard, hqc]
  decide

lemma total_multiplicity {v : Finset α} {b : Family α} (hs : b ⊆ v.powersetCard 4)
    (hv : #v = 58) :
    ∑ f ∈ v.powersetCard 5, #(down b f) = #b * 54 := by
  rw [show (∑ f ∈ v.powersetCard 5, #(down b f)) = ∑ q ∈ b, #(up (v.powersetCard 5) q)
    from flipSum _ _ (fun f q => q ⊆ f)]
  apply sum_const_nat
  intro q hq
  obtain ⟨hqv,hqc⟩ := mem_powersetCard.mp (hs hq)
  rw [up, card_filter_powersetCard_subset q v 5 hqv (by omega), hv, hqc]
  decide

lemma overlap_pair {v p q : Finset α} (hv : #v = 58)
    (hp : p ∈ v.powersetCard 4) (hq : q ∈ v.powersetCard 4) :
    #((v.powersetCard 5).filter fun f => p ⊆ f ∧ q ⊆ f) =
    #((v.powersetCard 3).filter fun t => t ⊆ p ∧ t ⊆ q) + (if p = q then 50 else 0) := by
  obtain ⟨hpv,hpc⟩ := mem_powersetCard.mp hp
  obtain ⟨hqv,hqc⟩ := mem_powersetCard.mp hq
  have hU := union_subset hpv hqv
  have hI := (inter_subset_left (s₁:=p) (s₂:=q)).trans hpv
  have hcard := card_union_add_card_inter p q
  have hpos := card_le_card (subset_union_left (s₁:=p) (s₂:=q))
  have hu : ((v.powersetCard 5).filter fun f => p ⊆ f ∧ q ⊆ f) =
      up (v.powersetCard 5) (p ∪ q) := by ext; simp [union_subset_iff]
  have hd : ((v.powersetCard 3).filter fun t => t ⊆ p ∧ t ⊆ q) =
      down (v.powersetCard 3) (p ∩ q) := by ext; simp [subset_inter_iff]
  rw [hu,hd,card_down_powerset hI, card_powersetCard]
  by_cases h : #(p ∪ q) ≤ 5
  · rw [up, card_filter_powersetCard_subset _ _ _ hU h, hv]
    by_cases heq : p = q
    · subst q
      rw [union_idempotent, show p ∩ p = p by simp, hpc, if_pos rfl]; decide
    · have hne : #(p ∪ q) ≠ 4 := by
        intro hc
        exact heq ((eq_of_subset_of_card_le (subset_union_left (s₁:=p) (s₂:=q))
          (by omega)).trans (eq_of_subset_of_card_le subset_union_right (by omega)).symm)
      rw [if_neg heq, show #(p ∪ q) = 5 by omega, show #(p ∩ q) = 3 by omega]
      decide
  · have hempty : up (v.powersetCard 5) (p ∪ q) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨hf, hs⟩ := mem_up.mp hf
      exact h ((card_le_card hs).trans (mem_powersetCard.mp hf).2.le)
    have heq : p ≠ q := by
      rintro rfl
      simp [hpc] at h
    rw [if_neg heq, hempty, card_empty, Nat.choose_eq_zero_of_lt (by omega)]

lemma square_relation {v : Finset α} {b : Family α}
    (hs : b ⊆ v.powersetCard 4) (hv : #v = 58) :
    (∑ f ∈ v.powersetCard 5, #(down b f) ^ 2) =
      (∑ t ∈ v.powersetCard 3, #(up b t) ^ 2) + #b * 50 := by
  unfold down up
  rw [filter_sq _ _ (fun f q => q ⊆ f), filter_sq _ _ (fun t q => t ⊆ q)]
  have diag : #b * 50 = ∑ _ ∈ b, 50 := by simp
  rw [diag, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h50 : (50 : ℕ) = ∑ q ∈ b, if p = q then 50 else 0 := by simp [hp]
  rw [h50, ← sum_add_distrib]
  exact sum_congr rfl fun _ hq => overlap_pair hv (hs hp) (hs hq)

end Erdos827

/-! ## Small -/

namespace Erdos827

variable {α γ : Type*} [DecidableEq α]

/-- A triangle participating in a repetition along e inside q. -/
def Shared (c : Finset α → γ) (e q t : Finset α) : Prop :=
  t ∈ q.powersetCard 3 ∧ ∃ u ∈ q.powersetCard 3, t ≠ u ∧ c t = c u ∧ t ∩ u = e

def SharedAt (c : Finset α → γ) (q e : Finset α) : Prop :=
  ∃ t, Shared c e q t

lemma shared_pairs {v e : Finset α} {c : Finset α → γ}
    (hb : TwoBound v c) (he : e ∈ v.powersetCard 2) :
    #((Bad v c).filter (fun q => SharedAt c q e)) * 2 ≤ #v - 2 := by
  let s := (Bad v c).filter fun q => SharedAt c q e
  let tset := up (v.powersetCard 3) e
  obtain ⟨hev,hec⟩ := mem_powersetCard.mp he
  have htcard : #tset = #v - 2 := by
    dsimp [tset,up]
    rw [card_filter_powersetCard_subset _ _ _ hev (by omega),hec]
    simp
  suffices #s * 2 ≤ #tset * 1 by simpa only [htcard, mul_one] using this
  apply sandwich _ _ (Shared c e)
  · intro q hq
    obtain ⟨hq,t,ht⟩ := mem_filter.mp hq
    have hqv := (mem_powersetCard.mp (mem_bad.mp hq).1).1
    obtain ⟨htq,u,huq,hne,hcol,hte⟩ := ht
    subst e
    apply one_lt_card.mpr
    exact ⟨t, mem_filter.mpr ⟨mem_up.mpr ⟨powersetCard_mono hqv htq, inter_subset_left⟩,
        htq,u,huq,hne,hcol,rfl⟩,
      u, mem_filter.mpr ⟨mem_up.mpr ⟨powersetCard_mono hqv huq, inter_subset_right⟩,
        huq,t,htq,hne.symm,hcol.symm,inter_comm u t⟩, hne⟩
  · intro t ht
    obtain ⟨ht,het⟩ := mem_up.mp ht
    let A := ((Fiber v c e (c t)).erase t).image (fun u => t ∪ u)
    have hsub : (s.filter fun q => Shared c e q t) ⊆ A := by
      intro q hq
      obtain ⟨hq, htq,u,huq,hne,hcol,hte⟩ := mem_filter.mp hq
      obtain ⟨hqv,hqc⟩ := mem_powersetCard.mp (mem_bad.mp (mem_filter.mp hq).1).1
      have heu : e ⊆ u := hte ▸ inter_subset_right
      exact mem_image.mpr ⟨u, mem_erase.mpr ⟨hne.symm,
        mem_fiber.mpr ⟨powersetCard_mono hqv huq, heu, hcol.symm⟩⟩,
        (union_exact htq huq hne hqc).1⟩
    exact (card_le_card hsub).trans
      (card_image_le.trans (fiber_step hb (mem_powersetCard.mpr ⟨het,hec⟩) ht))

lemma pair_bound {v : Finset α} {c : Finset α → γ} (hb : TwoBound v c) :
    #(Bad v c) ≤ #(v.powersetCard 2) * ((#v - 2) / 2) := by
  have h₁ : ∀ q ∈ Bad v c, 1 ≤ #((v.powersetCard 2).filter (SharedAt c q)) := by
    intro q hq
    obtain ⟨hq,hnot⟩ := mem_bad.mp hq
    obtain ⟨hqv,hqc⟩ := mem_powersetCard.mp hq
    unfold Rainbow Set.InjOn at hnot
    push Not at hnot
    obtain ⟨t,ht,u,hu,heq,hne⟩ := hnot
    have hi := (union_exact ht hu hne hqc).2
    apply card_pos.mpr
    refine ⟨t ∩ u, mem_filter.mpr ⟨?_, t, ht, u, hu, hne, heq, rfl⟩⟩
    exact mem_powersetCard.mpr ⟨inter_subset_left.trans ((mem_powersetCard.mp ht).1.trans hqv),
      by omega⟩
  have h₂ : ∀ e ∈ v.powersetCard 2,
      #((Bad v c).filter fun q => SharedAt c q e) ≤ (#v - 2) / 2 :=
    fun e he => by have := shared_pairs hb he; omega
  simpa only [mul_one] using sandwich _ _ (SharedAt c) h₁ h₂

lemma small_nine {v : Finset α} {c : Finset α → γ} (hb : TwoBound v c)
    (hv : #v = 9) : ¬ v.powersetCard 4 ⊆ Bad v c := by
  intro hsub
  have h := (card_le_card hsub).trans (pair_bound hb)
  rw [card_powersetCard,card_powersetCard,hv] at h
  exact (by decide : ¬ Nat.choose 9 4 ≤ Nat.choose 9 2 * ((9-2)/2)) h

end Erdos827

/-! ## Balance -/

namespace Erdos827

variable {α γ : Type*} [DecidableEq α]

lemma choose58 : Nat.choose 58 3 = 30856 ∧ Nat.choose 58 5 = 4582116 := by
  have h2 := Nat.choose_succ_right_eq 58 2
  have h3 := Nat.choose_succ_right_eq 58 3
  have h4 := Nat.choose_succ_right_eq 58 4
  norm_num [Nat.choose_two_right] at h2 h3 h4
  omega

lemma square_min (d : ℕ) : 12*d ≤ d^2 + 36 := by
  rcases le_total d 6 with h | h
  · nlinarith [Nat.mul_le_mul_left d h]
  · nlinarith [Nat.mul_le_mul_left d h]

lemma square_eq (d : ℕ) (h : 12*d = d^2 + 36) : d = 6 := by
  by_contra hn
  have hs : (0:ℤ) < ((d:ℤ)-6)^2 := by
    apply sq_pos_of_ne_zero
    omega
  have hz : (12:ℤ)*d = (d:ℤ)^2 + 36 := by exact_mod_cast h
  linarith

lemma five_ineq (j : ℕ) (h : j ≤ 5) : j^2 + 5 ≤ 6*j + (if j = 0 then 5 else 0) := by
  by_cases hj : j = 0
  · simp [hj]
  rw [if_neg hj]
  have ht : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases ht with rfl|rfl|rfl|rfl|rfl <;> decide

lemma five_eq (j : ℕ) (h : j ≤ 5) (h₂ : 2 ≤ j)
    (hh : j^2 + 5 = 6*j + (if j = 0 then 5 else 0)) : j = 5 := by
  rw [if_neg (show j ≠ 0 by omega)] at hh
  by_contra hn
  have ht : j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases ht with rfl|rfl|rfl <;> norm_num at hh

lemma within_five {v f : Finset α} {b : Family α} (hs : b ⊆ v.powersetCard 4)
    (hf : f ∈ v.powersetCard 5) : #(down b f) ≤ 5 := by
  have hsub : down b f ⊆ f.powersetCard 4 := by
    intro q hq
    exact mem_powersetCard.mpr ⟨(mem_down.mp hq).2,
      (mem_powersetCard.mp (hs (mem_down.mp hq).1)).2⟩
  refine (card_le_card hsub).trans ?_
  rw [card_powersetCard,(mem_powersetCard.mp hf).2]
  decide

lemma clean_indicator (v : Finset α) (c : Finset α → γ) :
    (∑ f ∈ v.powersetCard 5, if #(down (Bad v c) f) = 0 then 5 else 0) =
    #(Clean v c) * 5 := by
  rw [← sum_filter]
  simp [Clean]

/-- Equality in the two counts forces regular extension degrees and the
    rule that two bad four-subsets in a five-set force all five. -/
lemma equality_case {v : Finset α} {c : Finset α → γ} (hv : #v = 58)
    (hb : TwoBound v c) (hall : ∀ f ∈ v.powersetCard 5, ¬ Rainbow c f) :
    (∀ t ∈ v.powersetCard 3, #(up (Bad v c) t) = 6) ∧
    (∀ f ∈ v.powersetCard 5, 2 ≤ #(down (Bad v c) f) → #(down (Bad v c) f) = 5) := by
  let b := Bad v c
  let d := fun t => #(up b t)
  let j := fun f => #(down b f)
  let tset := v.powersetCard 3
  let fset := v.powersetCard 5
  have hs : b ⊆ v.powersetCard 4 := filter_subset _ _
  have ht : #tset = 30856 := by rw [show tset = _ from rfl,card_powersetCard,hv,choose58.1]
  have hf : #fset = 4582116 := by rw [show fset = _ from rfl,card_powersetCard,hv,choose58.2]
  have hbnd : #b*2 ≤ #tset*3 := bad_bound hb
  have hsumd : ∑ t ∈ tset, d t = #b*4 := total_degree hs
  have hsumj : ∑ f ∈ fset, j f = #b*54 := total_multiplicity hs hv
  have hsquare : (∑ f ∈ fset, j f ^ 2) =
      (∑ t ∈ tset, d t ^ 2) + #b * 50 := square_relation hs hv
  have hclose : 2 * #(Clean v c) ≤ 3 * (#(Good v c) * 4) := by
    rw [← total_degree (show Good v c ⊆ v.powersetCard 4 from sdiff_subset)]
    exact clean_bound hb hall
  have hsize : #(Good v c) = 424270 - #b := by
    rw [Good, card_sdiff_of_subset hs, card_powersetCard,hv]
    have h := Nat.choose_succ_right_eq 58 3
    norm_num [choose58.1] at h
    change Nat.choose 58 4 - #b = _
    omega
  have pointD : ∀ t ∈ tset, 12 * d t ≤ d t ^ 2 + 36 := fun _ _ => square_min _
  have pointF : ∀ f ∈ fset, j f ^ 2 + 5 ≤ 6*j f + (if j f = 0 then 5 else 0) :=
    fun _ h => five_ineq _ (within_five hs h)
  have hsumD := sum_le_sum pointD
  have hsumF := sum_le_sum pointF
  have hInd : (∑ f ∈ fset, if j f = 0 then 5 else 0) = #(Clean v c) * 5 := clean_indicator v c
  have hE : (∑ t ∈ tset, 12 * d t) = ∑ t ∈ tset, (d t ^ 2 + 36) ∧
      (∑ f ∈ fset, (j f ^ 2 + 5)) =
        ∑ f ∈ fset, (6*j f + (if j f = 0 then 5 else 0)) := by
    simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.nsmul_eq_mul] at hsumD hsumF ⊢
    omega
  exact ⟨fun t h => square_eq (d t) ((sum_eq_sum_iff_of_le pointD).mp hE.1 t h),
    fun f h hl => five_eq (j f) (within_five hs h) hl
      ((sum_eq_sum_iff_of_le pointF).mp hE.2 f h)⟩

end Erdos827

/-! ## Closure -/

namespace Erdos827

variable {α γ : Type*} [DecidableEq α]

/-- If two bad four-sets inside a five-set force all five, a triple
    together with all its extensions is a complete family of bad four-sets. -/
lemma close_extensions {v w t : Finset α} {b : Family α}
    (hb : b ⊆ v.powersetCard 4) (ht : #t = 3)
    (hw : w ⊆ v) (htw : t ⊆ w)
    (hbase : ∀ x ∈ w \ t, insert x t ∈ b)
    (hfull : ∀ f ∈ v.powersetCard 5, 2 ≤ #(down b f) → #(down b f) = 5) :
    w.powersetCard 4 ⊆ b := by
  intro q hq
  suffices ∀ k : ℕ, ∀ p ∈ w.powersetCard 4, #(p \ t) ≤ k → p ∈ b from this _ q hq le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro p hp hpk
    obtain ⟨hpw,hpc⟩ := mem_powersetCard.mp hp
    by_cases h : t ⊆ p
    · obtain ⟨x,hxp,hxt⟩ := exists_mem_notMem_of_card_lt_card (show #t < #p by omega)
      have heq : insert x t = p :=
        eq_of_subset_of_card_le (insert_subset hxp h)
          (by rw [card_insert_of_notMem hxt]; omega)
      rw [← heq]
      exact hbase x (mem_sdiff.mpr ⟨hpw hxp,hxt⟩)
    obtain ⟨a,ha⟩ := sdiff_nonempty.mpr h
    obtain ⟨hat,hap⟩ := mem_sdiff.mp ha
    let f := insert a p
    have hfc : #f = 5 := by rw [show f = insert a p from rfl,card_insert_of_notMem hap,hpc]
    have hfw : f ⊆ w := insert_subset (htw hat) hpw
    have hf : f ∈ v.powersetCard 5 := mem_powersetCard.mpr ⟨hfw.trans hw,hfc⟩
    have hbig : 1 < #(p \ t) := by
      have hu : #p < #(t ∪ p) :=
        card_lt_card ((ssubset_iff_of_subset subset_union_right).mpr
          ⟨a,mem_union_left _ hat,hap⟩)
      have hi := card_union_add_card_inter t p
      have hh : p \ t = p \ (t ∩ p) := by ext; simp
      rw [hh,card_sdiff_of_subset inter_subset_right]
      omega
    have step : ∀ y ∈ p \ t, f.erase y ∈ down b f := by
      intro y hy
      obtain ⟨hyp,_⟩ := mem_sdiff.mp hy
      have hyf : y ∈ f := mem_insert_of_mem hyp
      have hlt : #(f.erase y \ t) < k := by
        have hsub : f.erase y \ t ⊆ (p \ t).erase y := by
          intro x hx
          obtain ⟨hxf,hxt⟩ := mem_sdiff.mp hx
          obtain ⟨hxy,hx'⟩ := mem_erase.mp hxf
          refine mem_erase.mpr ⟨hxy, mem_sdiff.mpr ⟨?_, hxt⟩⟩
          exact (mem_insert.mp hx').resolve_left (fun he => hxt (he.symm ▸ hat))
        have hh := card_le_card hsub
        rw [card_erase_of_mem hy] at hh
        omega
      have h4 : f.erase y ∈ w.powersetCard 4 :=
        mem_powersetCard.mpr ⟨(erase_subset _ _).trans hfw,
          by rw [card_erase_of_mem hyf, hfc]⟩
      exact mem_down.mpr ⟨ih _ hlt _ h4 le_rfl,erase_subset _ _⟩
    obtain ⟨y,hy,z,hz,hne⟩ := one_lt_card.mp hbig
    have hne' : f.erase y ≠ f.erase z := by
      intro heq
      have hyf : y ∈ f := mem_insert_of_mem (mem_sdiff.mp hy).1
      have hh := mem_erase.mpr ⟨hne,hyf⟩
      rw [← heq] at hh
      exact notMem_erase _ _ hh
    have h5 := hfull f hf (one_lt_card.mpr ⟨_,step y hy,_,step z hz,hne'⟩)
    have heq : down b f = f.powersetCard 4 := by
      apply eq_of_subset_of_card_le
      · intro s hs
        exact mem_powersetCard.mpr ⟨(mem_down.mp hs).2,(mem_powersetCard.mp
          (hb (mem_down.mp hs).1)).2⟩
      · rw [card_powersetCard,hfc,h5]; decide
    have hp' : p ∈ down b f := by
      rw [heq]
      exact mem_powersetCard.mpr ⟨subset_insert _ _, hpc⟩
    exact (mem_down.mp hp').1

lemma bound_sub {v w : Finset α} {c : Finset α → γ}
    (hb : TwoBound v c) (hw : w ⊆ v) : TwoBound w c := by
  intro e he r
  apply le_trans _ (hb e (powersetCard_mono hw he) r)
  apply card_le_card
  intro t ht
  exact mem_fiber.mpr ⟨powersetCard_mono hw (mem_fiber.mp ht).1,(mem_fiber.mp ht).2⟩

theorem rainbow58 {v : Finset α} {c : Finset α → γ} (hv : #v = 58)
    (hb : TwoBound v c) : ∃ f ∈ v.powersetCard 5, Rainbow c f := by
  by_contra! hall
  obtain ⟨hdeg,hfull⟩ := equality_case hv hb hall
  have hnon : (v.powersetCard 3).Nonempty :=
    card_pos.mp (by rw [card_powersetCard,hv,choose58.1]; decide)
  obtain ⟨t,ht⟩ := hnon
  have hd := hdeg t ht
  obtain ⟨htv,htc⟩ := mem_powersetCard.mp ht
  let X := (v \ t).filter fun x => insert x t ∈ Bad v c
  have hX : up (Bad v c) t ⊆ X.image (fun x => insert x t) := by
    intro q hq
    obtain ⟨hq,htq⟩ := mem_up.mp hq
    obtain ⟨hqv,hqc⟩ := mem_powersetCard.mp (mem_bad.mp hq).1
    obtain ⟨x,hxq,hxt⟩ := exists_mem_notMem_of_card_lt_card (show #t < #q by omega)
    have hx : insert x t = q :=
      eq_of_subset_of_card_le (insert_subset hxq htq)
        (by rw [card_insert_of_notMem hxt]; omega)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hqv hxq,hxt⟩,hx.symm ▸ hq⟩,hx⟩
  have h6 : 6 ≤ #X := by rw [← hd]; exact (card_le_card hX).trans card_image_le
  obtain ⟨Y,hYX,hY⟩ := exists_subset_card_eq h6
  have hYdiff : Y ⊆ v \ t := hYX.trans (filter_subset _ _)
  let w := t ∪ Y
  have hw : w ⊆ v := union_subset htv (hYdiff.trans sdiff_subset)
  have hwc : #w = 9 := by
    have hdis : Disjoint t Y := disjoint_of_subset_right hYdiff disjoint_sdiff_self_right
    rw [show w = t ∪ Y from rfl,card_union_of_disjoint hdis,htc,hY]
  have hbase : ∀ x ∈ w \ t, insert x t ∈ Bad v c := by
    intro x hx
    have hh := mem_sdiff.mp hx
    exact (mem_filter.mp (hYX ((mem_union.mp hh.1).resolve_left hh.2))).2
  have hall4 := close_extensions (show Bad v c ⊆ v.powersetCard 4 from filter_subset _ _)
    htc hw (show t ⊆ w from subset_union_left) hbase hfull
  apply small_nine (bound_sub hb hw) hwc
  exact fun _ h => mem_bad.mpr ⟨h,(mem_bad.mp (hall4 h)).2⟩

end Erdos827

/-! ## Plane -/

namespace Erdos827

namespace Plane

abbrev Pt := ℝ × ℝ

def d2 (p o : Pt) : ℝ := (p.1-o.1)^2 + (p.2-o.2)^2

def det (a b d : Pt) : ℝ :=
  (b.1-a.1)*(d.2-a.2) - (b.2-a.2)*(d.1-a.1)

def General (v : Finset Pt) : Prop :=
  (∀ a ∈ v, ∀ b ∈ v, ∀ d ∈ v, a ≠ b → a ≠ d → b ≠ d → det a b d ≠ 0) ∧
  (∀ o : Pt, ∀ r : ℝ, #(v.filter fun p => d2 p o = r) ≤ 3)

/-- r is the squared radius of a circle through all points of t. -/
def On (t : Finset Pt) (o : Pt) (r : ℝ) : Prop := ∀ p ∈ t, d2 p o = r

def diff (a b : Pt) : ℝ := b.1^2 + b.2^2 - a.1^2 - a.2^2

lemma bisector (a b o : Pt) : d2 a o = d2 b o ↔
    2 * ((b.1-a.1)*o.1 + (b.2-a.2)*o.2) = diff a b := by
  unfold d2 diff
  constructor <;> intro h <;> linarith

lemma solve_zero (a b k l x y : ℝ) (hne : a*l-b*k ≠ 0)
    (h₁ : a*x + b*y = 0) (h₂ : k*x + l*y = 0) : x = 0 ∧ y = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show (a*l-b*k)*x = 0 from by
      linear_combination l*h₁ - b*h₂)).resolve_left hne
  · apply (mul_eq_zero.mp (show (a*l-b*k)*y = 0 from by
      linear_combination a*h₂ - k*h₁)).resolve_left hne

lemma exists_circle {a b d : Pt} (h : det a b d ≠ 0) :
    ∃ w : Pt × ℝ, On {a,b,d} w.1 w.2 := by
  let x := (diff a b * (d.2-a.2) - diff a d * (b.2-a.2)) / (2*det a b d)
  let y := (diff a d * (b.1-a.1) - diff a b * (d.1-a.1)) / (2*det a b d)
  let o : Pt := (x,y)
  have hb : d2 a o = d2 b o := by
    rw [bisector]
    dsimp [o,x,y]
    field_simp
    unfold det
    ring
  have hd : d2 a o = d2 d o := by
    rw [bisector]
    dsimp [o,x,y]
    field_simp
    unfold det
    ring
  refine ⟨(o,d2 a o), ?_⟩
  intro p hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · rfl
  · exact hb.symm
  · exact hd.symm

lemma unique_circle {a b d o u : Pt} {r s : ℝ} (h : det a b d ≠ 0)
    (ho : On {a,b,d} o r) (hu : On {a,b,d} u s) : o = u ∧ r = s := by
  have h₁ := (bisector a b o).mp ((ho a (by simp)).trans (ho b (by simp)).symm)
  have h₂ := (bisector a b u).mp ((hu a (by simp)).trans (hu b (by simp)).symm)
  have h₃ := (bisector a d o).mp ((ho a (by simp)).trans (ho d (by simp)).symm)
  have h₄ := (bisector a d u).mp ((hu a (by simp)).trans (hu d (by simp)).symm)
  unfold det at h
  obtain ⟨hx,hy⟩ := solve_zero _ _ _ _ (o.1-u.1) (o.2-u.2) h (by linarith) (by linarith)
  have heq := Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy) (x:=o) (y:=u)
  subst u
  exact ⟨rfl, (ho a (by simp)).symm.trans (hu a (by simp))⟩

lemma norm_pos {a b : Pt} (hab : a ≠ b) : 0 < (a.1-b.1)^2+(a.2-b.2)^2 := by
  by_cases h : a.1 = b.1
  · have h₂ : a.2 ≠ b.2 := fun he => hab (Prod.ext h he)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h₂))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)

/-- There are at most two possible centres through a fixed pair at a
    fixed radius.  If there are two, their sum is the sum of the points. -/
lemma two_centers {a b x y : Pt} {r : ℝ} (hab : a ≠ b) (hxy : x ≠ y)
    (hax : d2 a x = r) (hbx : d2 b x = r)
    (hay : d2 a y = r) (hby : d2 b y = r) : y = (a.1+b.1-x.1,a.2+b.2-x.2) := by
  unfold d2 at hax hbx hay hby
  have hd : (a.1-b.1)*(x.1-y.1) + (a.2-b.2)*(x.2-y.2) = 0 := by linarith
  have hdet : (a.1-b.1)*(x.2-y.2) - (a.2-b.2)*(x.1-y.1) ≠ 0 := by
    have hp := mul_pos (norm_pos hab) (norm_pos hxy)
    intro hz
    have hsq := congrArg (fun v : ℝ => v^2) hd
    have hsq' := congrArg (fun v : ℝ => v^2) hz
    linarith only [hp, hsq, hsq']
  obtain ⟨hx,hy⟩ := solve_zero _ _ _ _ (x.1+y.1-a.1-b.1) (x.2+y.2-a.2-b.2)
    hdet (by linarith) (by linarith)
  exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)

end Plane

end Erdos827

/-! ## Radius58 -/

namespace Erdos827

namespace Plane

def circle (t : Finset Pt) : Pt × ℝ :=
  Classical.epsilon (fun w : Pt × ℝ => On t w.1 w.2)

def center (t : Finset Pt) : Pt := (circle t).1
def radiusSq (t : Finset Pt) : ℝ := (circle t).2

lemma circle_on {v t : Finset Pt} (hg : General v) (ht : t ∈ v.powersetCard 3) :
    On t (center t) (radiusSq t) := by
  obtain ⟨htv,htc⟩ := mem_powersetCard.mp ht
  obtain ⟨a,b,d,hab,had,hbd,rfl⟩ := card_eq_three.mp htc
  have hne := hg.1 a (htv (by simp)) b (htv (by simp)) d (htv (by simp)) hab had hbd
  exact Classical.epsilon_spec (exists_circle hne)

lemma circle_unique {v t : Finset Pt} (hg : General v) (ht : t ∈ v.powersetCard 3)
    {o : Pt} {r : ℝ} (ho : On t o r) : center t = o ∧ radiusSq t = r := by
  have h := circle_on hg ht
  obtain ⟨htv,htc⟩ := mem_powersetCard.mp ht
  obtain ⟨a,b,d,hab,had,hbd,rfl⟩ := card_eq_three.mp htc
  have hne := hg.1 a (htv (by simp)) b (htv (by simp)) d (htv (by simp)) hab had hbd
  exact unique_circle hne h ho

lemma full_circle {v t : Finset Pt} (hg : General v) (ht : t ∈ v.powersetCard 3)
    {o : Pt} {r : ℝ} (ho : On t o r) :
    t = v.filter (fun p => d2 p o = r) := by
  obtain ⟨htv,htc⟩ := mem_powersetCard.mp ht
  apply eq_of_subset_of_card_le
  · exact fun p hp => mem_filter.mpr ⟨htv hp, ho p hp⟩
  · rw [htc]
    exact hg.2 o r

lemma two_bound {v : Finset Pt} (hg : General v) : TwoBound v radiusSq := by
  intro e he r
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
  let F := Fiber v radiusSq {a,b} r
  have hOn : ∀ t ∈ F, On t (center t) r := by
    intro t ht
    obtain ⟨htv,_,htr⟩ := mem_fiber.mp ht
    exact htr ▸ circle_on hg htv
  have hpair : ∀ t ∈ F, d2 a (center t) = r ∧ d2 b (center t) = r := by
    intro t ht
    have hsub := (mem_fiber.mp ht).2.1
    exact ⟨hOn t ht a (hsub (by simp)),hOn t ht b (hsub (by simp))⟩
  have hinj : Set.InjOn center ↑F := by
    intro t ht u hu htu
    have hT := full_circle hg (mem_fiber.mp ht).1 (hOn t ht)
    have hU := full_circle hg (mem_fiber.mp hu).1 (hOn u hu)
    rw [htu] at hT
    exact hT.trans hU.symm
  change #F ≤ 2
  rcases eq_empty_or_nonempty F with hf|⟨t,ht⟩
  · rw [hf,card_empty]; decide
  let x := center t
  let y : Pt := (a.1 + b.1 - x.1, a.2 + b.2 - x.2)
  have hmap : Set.MapsTo center ↑F (↑({x,y} : Finset Pt)) := by
    intro u hu
    change center u ∈ ({x,y} : Finset Pt)
    by_cases heq : x = center u
    · exact mem_insert.mpr (Or.inl heq.symm)
    have ht' := hpair t ht
    have hu' := hpair u hu
    have hy : center u = y := two_centers hab heq ht'.1 ht'.2 hu'.1 hu'.2
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr hy))
  exact (card_le_card_of_injOn center hmap hinj).trans card_le_two

/-- Main statement in real planar coordinates.  The existential and
    uniqueness clauses preclude a vacuous notion of circumradius.
    The last clause quantifies over arbitrary circles, not a chosen one. -/
theorem plane58 {v : Finset Pt} (hv : 58 ≤ #v) (hg : General v) :
    ∃ f : Finset Pt, f ⊆ v ∧ #f = 5 ∧
      (∀ t ∈ f.powersetCard 3, ∃! w : Pt × ℝ, On t w.1 w.2) ∧
      ∀ t ∈ f.powersetCard 3, ∀ u ∈ f.powersetCard 3,
        ∀ o p : Pt, ∀ r : ℝ, On t o r → On u p r → t = u := by
  obtain ⟨w,hwv,hw⟩ := exists_subset_card_eq hv
  obtain ⟨f,hf,hr⟩ := rainbow58 hw (bound_sub (two_bound hg) hwv)
  obtain ⟨hfw,hfc⟩ := mem_powersetCard.mp hf
  have hfv := hfw.trans hwv
  refine ⟨f,hfv,hfc,?_,?_⟩
  · intro t ht
    have htv := powersetCard_mono hfv ht
    refine ⟨circle t,circle_on hg htv,?_⟩
    intro y hy
    obtain ⟨h₁,h₂⟩ := circle_unique hg htv hy
    exact Prod.ext h₁.symm h₂.symm
  · intro t ht u hu o p r h₁ h₂
    have h₃ := (circle_unique hg (powersetCard_mono hfv ht) h₁).2
    have h₄ := (circle_unique hg (powersetCard_mono hfv hu) h₂).2
    exact hr ht hu (h₃.trans h₄.symm)

#print axioms Erdos827.rainbow58
#print axioms plane58

end Plane

end Erdos827

end
