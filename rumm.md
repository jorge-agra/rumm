# The Rumm Language

This description of the Rumm language provides syntax where expressions in brackets like `<formula>` are syntactic constructs. It also provides examples, which assume the `set.mm` database is used.

The Rumm language deals with three kinds of expressions:
- [formulas](#formulas),
- [theorems](#theorems),
- [tactics](#tactics).

At top level, Rumm files list tactic scripts and proofs.
Tactic scripts are sub-routine-like proof elements which can be called with variable parameters. The `tactics` keyword allows to declare such a tactics script:
```
tactics <tactics name> (<parameter ID> ... <parameter ID>) <tactics>
```
A tactics script without parameters may carry *tags*, which [`usetag`](#the-usetag-built-in-tactics) finds it by. The list may not be empty:
```
tactics <tactics name> () tags [<tag>, ..., <tag>] <tactics>
```
A tactics script of an included file, or of the library of a `rumm serve` request, that cites a theorem the database does not have is skipped, with a warning naming the script and the missing labels, and the rest of the file is still used. In `rumm file.rmm` the warning goes to stderr; in `rumm serve` it is in the `warnings` of the response. In the file `rumm file.rmm` runs, an unknown label is an error wherever it is, and, as any other error in a file, stops Rumm from loading it.

Tactics scripts allow modularity. Common proof schemes can be described in script tactics, and reused in several proofs, or as sub-tactics.

Proofs simply tell the Rumm program to apply the given tactics to generate a proof for a given theorem statement. They are the starting point for proof elaboration.
```
proof <statement> <tactics>
```
In addition, the `load` keyword tells the program to load the specified MM database file.
```
load <filename>
```

## Including tactics files

`include "<path>"` expands another `.rmm` file's tactics at that point in source order.
For example, from the repository root, create these three files and run `rumm example.rmm`:

```rmm
// example.rmm
load "rumm/tests/fixtures/mini.mm"
tactics base () { apply ~df-tru }
include "lib/middle.rmm"
proof ~dftru { use shared }

// lib/middle.rmm
include "nested/tactics.rmm"

// lib/nested/tactics.rmm
tactics shared () { use base }
```

Each include operand is relative to the file containing it; absolute operands also work.
Root `load` paths keep their existing process-relative meaning. In batch, put a successful
`load` before the first include (`put load before include` otherwise). A path library in
`rumm serve` already has the process database and needs no load.

Canonical paths are visited once per root parse, starting with the root. Cycles and duplicate
includes are skipped with an `already included` warning naming the path. Child definitions
replace earlier root definitions; later root definitions replace child definitions. Replacement
keeps the original dictionary position and uses the replacement's tags for `usetag`.

Every child `load` is ignored with a warning; it never opens or changes the database. Every
child `proof` is ignored with a warning, including multiline proofs and proofs of unknown
labels: no proof label is resolved. A proof the end of the child file cuts short (an unclosed
`{` or `$`) is an error. Only root proofs run in batch or supply a missing tactic
for `prove`. A child tactic citing a missing label is skipped with a warning such as
`child.rmm: tactics bad skipped: the database has no ~missing`. Other child syntax errors
fail the root parse before batch proofs run. Include errors name the attempted path, including
file and one-based directive line; nested syntax errors name the child and its error line.
Batch warnings go to stderr; both serve methods return them in `warnings`.

For both `prove` and `apply`, use the `library` path field for includes. `library_text` rejects
all includes, relative or absolute, before any filesystem lookup, with
`include requires a file library; use library instead of library_text`. Joined text libraries
(including personal RUMM_LIBRARY files joined by consumers) must be self-contained.
`import` stays reserved and rejected. Work-variable numbering accounts for the complete
included library, alongside the request state and tactic in `apply`.

## Metavariables

A metavariable stands for a formula that is not known yet. It is written `&`, an uppercase letter and a number: `&W1`, `&C12`, `&S3`.

Metavariables are not declared in the database: Rumm handles them itself and loads the database unchanged. For that reason a database may not declare a symbol of two or more characters starting with `&` (such as `$v &W1 $.`), and Rumm refuses to load one that does. The single `&`, a constant of set.mm, is fine.

The letter gives the type. Rumm takes the typecodes that have a `$f`, in the order they first appear, and gives each one the first letter of its name that is still free (or any free letter if none is). With set.mm this gives `&W` for `wff`, `&S` for `setvar` and `&C` for `class`; a database with the typecodes `wff`, `term` and `var` would get `&W`, `&T` and `&V`. This is the scheme MMX uses for its work variables. Types are checked: giving a wff to a class metavariable, in a `with` substitution for example, fails with `WrongTypecode`. A letter that matches no typecode is an unknown symbol.

There is no fixed supply of metavariables. When a tactics needs a new one, for example for a variable that `apply` cannot determine, Rumm creates it. New metavariables get their numbers only when the result is printed, starting after the highest number the script already uses for that letter.

A finished proof cannot contain metavariables. If any are left, in a step or in a substitution, the proof fails with `UnresolvedMetavariables` naming them (`Failure: UnresolvedMetavariables("&C2")`) and nothing is exported. Metavariables bound by `match` or `find` are replaced by their values before this check. A `$d` condition involving a metavariable is checked once the metavariable is bound. If the value Rumm inferred for a variable of the cited theorem violates it, the message names the variable and that value, and suggests giving another one using `with`.

## Tactics

When evaluated, tactics generate proofs. Tactics are evaluated within a *context* with the following properties:
- a **goal**: the goal is the formula to be currently proven. In Rumm, there is always a single goal at any point of the program.
- **hypotheses**: this is a set of formulas known to be proven. When a proof is initiated for a given theorem, this includes all theorem's (`\$e`, essential) hypotheses. Along the proof process, intermediate subgoals are added to this list.
- **local variables**: variables are strongly typed and can be either formula variables (with identifiers prefixed with `+`), theorem variables (prefixed with `≈`), or tactics variables (prefixed with `@`).

Tactics may succeed and return a proof, or fail. Tactics themselves are generally enclosed within brackets `{ ... }`. 

### **The `!` built-in tactics**

This is the simplest possible tactics: it attempts to match the goal with one of the hypotheses or already proven subgoals. Its syntax is a single exclamation mark sign, `!`.

---

### **The `?` built-in tactics**

This is a placeholder for a proof that is not written yet. In a normal run it always fails, but it lets you write a syntactically correct Rumm file where a tactics is needed. Its syntax is a single question mark sign, `?`.

In a [stepwise request](#stepwise-requests) it does not fail: the goal is left open in the returned proof state.

---

### **The `decide` built-in tactics**

`{ decide ring-eval simp }` hands the goal over to external *deciders*, identified by name. The names are free identifiers (there may be none) and mean nothing to Rumm, which never runs a decider itself. In a stepwise request the goal is returned as an open goal carrying the names (`"deciders": ["ring-eval", "simp"]`), and it is up to the caller to pass it on.

A normal run has no proof state to return, so a proof that reaches `decide` is incomplete and fails with `OpenGoals`, naming the deciders. `decide` itself always succeeds, so inside `try` or `find` it should come after the alternatives that can actually prove the goal.

---

### **The `apply` built-in tactics**

This is the atomic building block for proofs, applying a single theorem.
```
{ apply <statement> <tactics> ... <tactics> with <statement> <formula> ... <statement> <formula> }
```
The theorem specified by `<statement>` is applied. A list of tactics is provided following the theorem's statement name, which will be used to recursively prove each of the theorem's essential hypotheses. The single goal for these tactics will be the hypothesis, with the theorems variables substitued in the current context. In some cases, there are variables which don't appear in the theorem's statement. 

This example applies the `~a1i` theorem, and attempts to match the hypothesis with already proven statements.
```
{ apply ~a1i ! }
```

This example applies syllogism `~syl` to the current goal:
```
syl.1 $e |- ( ph -> ps ) $.
syl.2 $e |- ( ps -> ch ) $.
$( An inference version of the transitive laws for implication $)
syl $p |- ( ph -> ch ) $= ( wi a1i mpd ) ABCDBCFAEGH $.
```
Since `~syl`'s final statement, `( ph -> ch )`, does not include the `ps` wff variable, one has to provide it manually using the `with` keyword.
```
{ apply ~syl ! ! with ~wps $ A e. V $ }
```

Without the `with`, `ps` is a metavariable, and the first hypothesis that can be proved binds it. Hypotheses are proved left to right, so a tactics may bind it to a value that makes a later hypothesis unprovable. `apply` then goes back: it runs the earlier tactics again, refusing the bindings that led to the failure, so that a `try` there moves on to its next alternative. For example, in
```
{ apply ~syl { try { apply ~id } { apply ~simpr } } ! }
```
if `~id` proves the first hypothesis but leaves the second with no match, `~simpr` is tried next. Three limits apply:
- Only a hypothesis whose proof bound a metavariable that the failure depends on is tried again.
- A `find` that is run again does not look for another candidate.
- A run goes back at most 100 times. After that, the first proof found for a hypothesis is final.

If nothing works, the error is that of the first failure.

---

### **The `subgoal` built-in tactics**

Rumm generally works top-down, i.e. one starts with a proof for the last step of the final results, and then works one's way to more elementary sub-proofs. This tactics allows to write proofs "bottom up", i.e. first provide a proof for an arbitrary statement, and then the proof for the current goal, whereas the subgoal is already proven.
```
{ subgoal <tactics> <formula> <tactics> }
```
The formula provided is the statement of the subgoal.
The first tactics, listed before that formula, is applied to find a proof for that subgoal.
The second tactics, listed after the formula, is applied to find a proof for the final goal, whereas the formula is a known true statement, and can be found e.g. using the `!` tactics.
Metavariables bound while proving the subgoal stay bound in the second tactics.

---

### **The `try` built-in tactics**

This tactics allows to try a sequence of different tactics.
```
{ try <tactics> ... <tactics> }
```
Each tactics is applied to prove the current goal, and the `try` tactics return the proof provided by first successful sub-tactics. This tactics fails if *all* sub-tactics fail. In the current implementation tactics are tried in the order they are provided. When the proof found binds metavariables in a way that a later hypothesis of an enclosing `apply` can't use, that `apply` may come back for the next alternative (see [`apply`](#the-apply-built-in-tactics)).

---

### **The `match` built-in tactics**

This tactics attempts to match a given fixed formula with a list of formulas, and applies different tactics based on the match.
```
{ match <formula> <formula> <tactics> ... <formula> <tactics> }
```
The formula to match is provided first. It is often the current goal.
Then, a list of couples for formula pattern and tactics are provided. 

Example:
```
{ match goal
    $ ( &W1 -> &W2 ) $ @T1
    $ ( &W1 /\ &W2 ) $ @T2
}
```
If the current goal is an implication `->`, this tactics applies `@T1`.
If it is a conjunction `/\`, it applies `@T2`.

The metavariables used in the matched formula pattern hold an expression that can be used in the provided tactics:
```
proof ~alinexa
{ match goal
    $ ( A. x &W1 <-> -. E. x &W2 ) $
    { apply ~bitri
        { apply ~imnang }
        { apply ~alnex }
        with ~wps $ A. x -. &W2 $
    }
}
```
The example above provides a tactics-based proof of [~alinexa](https://us.metamath.org/mpeuni/alinexa.html). The goal matches with the provided formula pattern `$ ( A. x &W1 <-> -. E. x &W2 ) $`, therefore the metavariable `&W1` holds the wff formula `( ph -> -. ps )`, while `&W2` holds `( ph /\ ps )`. Since `~bitri`'s final statement does not include the wff variable `ps`, the expression carried by `&W2` is used by an apply tactics to provide a substitution for it.

This plays the role of [mmj2](https://github.com/digama0/mmj2) work variables: it lets you work with parts of a formula without writing them out in full.

---

### **The `find` built-in tactics**

This tactics finds in the loaded database a theorem matching the given formula template, and applies the given tactics.
```
{ find <tactics> <formula> <tactics> }
```
If a match with the given formula is found, the first tactics provided is used to find a proof for the theorem's hypotheses. Note that only one tactics is provided for all hypotheses.
Then the second tactics is applied to prove the given formula itself.

The formula can match a theorem in two ways: it may be an instance of the theorem's statement (the statement's variables are bound to parts of the formula), or the formula's metavariables may be bound to parts of the statement. The first way is tried first. `finddf` works the same way, but only looks at definitions (axioms whose label starts with `df-`).

---

### **The `findhyp` built-in tactics**
This tactics finds an hypothesis matching the given formula template and applies the given tactics when a match is found. 
```
{ findhyp <formula> <tactics> }
```
Similarly to the `match` tactics, the metavariables in the formula template can be used in the provided tactic to resolve the goal.
```
proof ~con3i
{ findhyp
    $ ( &W1 -> &W2 ) $
    { apply ~nsyl
        { apply ~id }
        !
        with ~wps $ &W2 $
    }
}
```
The above example provides a tactics-based proof of [~con3i](https://us.metamath.org/mpeuni/con3i.html). The metavariable `&W1` holds the wff formula `ph`, while `&W2` holds the wff formula `ps`, the latter is used by the `with` keyword to provide a formula for the unknown wff variable of `~nsyl`.

---

### **The `use` built-in tactics**

This tactics allows to use a generic tactics script.
```
{ use <tactics name> <parameter> ... <parameter> }
```
Each parameter is evaluated, and the tactics script is executed with additional context variables corresponding to each of the parameters.
Parameters are evaluated where the `use` appears, so a metavariable bound there by `match` or `find` is passed by its value. For example, when proving `~abbi`, after `match goal $ ( A. x &W1 -> &C1 = &C2 ) $` the call `{ use foo $ &W1 $ }` passes `( ph <-> ps )` to `foo`. A tactics passed as a parameter also keeps the bindings of the place where it was written.
The `<parameter>` tag represents either a formula `<formula>`, a theorem `<statement>`, a tactics `<tactics>` or a substitution list provided with the `with` keyword.

In the example below, a tactics script named "example" is defined, taking one tactics parameter named `@T`.
It is then used to prove a theorem `~ex1`, whereas the tactics `!` is going to be applied for parameter `@T`.
```
tactics example(@T) {
    apply ~a1i @T
}

proof ~ex1 {
    use example !
}
```
The following example contains a tactics script that takes a substitution list `*U` as parameter.
Such parameter is used to prove the theorem [~pm2.43a](https://us.metamath.org/mpeuni/pm2.43a.html), where an explicit list is provided as substitution for `*U`.
```
tactics example ( with *U )
{ apply ~mpid 
    { apply ~id }
    !
    with *U
}

proof ~pm2.43a {
    use example with ~wch $ ps $
}
```
The `with` keyword can also be combined with the substitution keyword `s/`:
```
tactics example ( with *U )
{ match goal
    $ ( &W1 -> ( &W2 -> &W3 ) ) $
    { apply ~syl9
        !
        { apply ~pm2.27 }
        with ~wch s/ *U / $ &W3 $
    }
}

proof ~com23 {
    use example with ~wps $ ch $
}
```
The metavariable  `&W3` holds the formula `( ps -> th )`, derived from the `match` tactics. The explicit substitution list given as parameter to the `use` tactics is then used to replace `ps` with `ch` in `&W3`, therefore deriving `( ch -> th )`, which is the sub-formula we need to prove [~com23](https://us.metamath.org/mpeuni/com23.html).

---

### **The `usetag` built-in tactics**

This tactics tries every tactics script that has a given tag.
```
{ usetag <tag> }
```
The scripts are tried in the order they are defined, each as a `use` without parameters, and the first one that proves the goal wins. A script that fails leaves nothing behind. If all of them fail, `usetag` fails with `NoMatchFound`, and if no script has the tag, with `UnknownTag`; inside `try`, both move on to the next alternative.

A tagged script may use its own tag for its subgoals:
```
tactics closure_known () tags [closure] !
tactics closure_add () tags [closure] { apply ~addcld { usetag closure } { usetag closure } }
```
Each `usetag` counts toward the [depth limit](#depth-limit). In addition, a `usetag` that comes back to a goal it is already trying to prove, with nothing new to cite, fails at once. Goals that differ only in the names of their metavariables count as the same.

---

## The closure library

`closure-setmm.rmm` is a library for set.mm. Its `{ usetag closure }` proves goals such as `( ph -> ( ( A ^ 2 ) + -u 1 ) e. CC )` or `` ( ph -> ( abs ` A ) e. RR ) `` from what is known of the variables: hypotheses, earlier steps, or parts of the antecedent. It covers sums, differences, products, quotients, negation, powers, `sin`, `cos`, `abs`, the usual constants, and going from `RR`, `NN0` or `NN` to `CC`. The divisor's `=/= 0` must be a hypothesis or an earlier step. To extend it, define more scripts with `tags [closure]`.

## Stepwise requests

Besides a normal run (`rumm file.rmm`), Rumm can apply a single tactics to one open goal of a *proof state* supplied by the caller. This is the `apply` request of `rumm serve`, described in `PROTOCOL.md`. The caller sends the whole state and gets the whole new state back; Rumm keeps nothing between requests.

Tactics run as in a normal run, with these differences:

- `?` and `decide` leave the goal open instead of failing. Other failures still fail their branch, so `try`, `match` and `find` behave as usual.
- Partial progress is kept. Given `tactics half () { apply ~syl ? ? }`, applying `half` to `( ph -> ch )` cites `syl` and returns two open goals, `( ph -> &W1 )` and `( &W1 -> ch )`. A tactics that fails for any other reason makes the request fail, and the state is unchanged.
- Missing tactics arguments count as `?`. If `{ use name }` passes fewer arguments than `name` takes, each missing tactics parameter (`@T`) acts as `?`, so `{ use definition }` is the same as `{ use definition ? ? ? }`. A parameter that is never reached has no effect. In a normal run a missing parameter stays unbound and fails when it is used. Other kinds of parameters stay unbound in both cases, and too many arguments is always an error.
- The goal may contain metavariables. `apply` and `!` bind them when the cited statement or hypothesis determines them: applying `~id` to `( ph -> &W1 )` binds `&W1` to `ph`, and the binding is applied to every step and open goal of the returned state. `find`, `finddf`, `findhyp` and `match` never bind the goal's metavariables. In their patterns a metavariable is local to the branch, so a library's `&W1` there is not the state's `&W1`.
- A goal proved by a hypothesis alone (`!` as the whole tactics) does not get a step of its own: the steps that cited it cite the hypothesis instead. This is refused for the final goal, since nothing cites it.

## Depth limit

Tactics can call each other recursively, and a script can make them loop (`equality` calling `deduction` calling `equality`, ...). To stop such a loop with an error instead of a stack overflow, Rumm limits how deeply tactics can nest. The default limit is 100 (the stock `set.rmm` proofs nest about 20 deep), and `--max-depth <N>` changes it. A tactics that goes deeper fails with `DepthLimitExceeded`, like any other failure: `try` moves on to its next alternative, and otherwise the proof fails and Rumm goes on to the next one.

## Options

By default a proof may only cite statements that come before its theorem in the database, so that it verifies in place. Applying a later statement fails with `CitedAfterGoal`, and `find` does not see later statements. `--cite-later` lifts this restriction: each theorem is proved as if it were added at the end of the database, so it may cite any statement, itself included. Such proofs do not verify in place.

`--fill-setvars` replaces each setvar metavariable left unbound with a setvar that the proof does not already use: the first one in database order whose `$d` conditions the theorem declares, or the first one if there is none. Metavariables of other types still make the proof fail.

`--adopt-dv` accepts `$d` conditions that a cited theorem requires but the theorem being proved does not declare. Instead of failing, Rumm adds them to the exported proof (`$d ph x`). A `$d` whose two sides share a variable (as `$d x x` would) is still an error.

These last two options correspond to MMX's `fillSetvars` and `adoptDv`. In `rumm serve`, the `prove` and `apply` requests accept all three as the fields `cite_later`, `fill_setvars` and `adopt_dv`.

`--quiet` hides the trace of the proof search. For each proof Rumm then prints only the `Proof for "<label>":` line, followed by `Success` and the proof, or by `Failure: ...`. On long scripts printing the trace takes most of the time: the 786 proofs of mm-tactics' `solver3.rmm` produce about 75 MB of it.

## Failures

When a proof cannot be built or exported, Rumm reports `Failure` for that proof and moves on to the next one. Typical causes are an open goal (`OpenGoals`), an unbound metavariable (`UnresolvedMetavariables("&W1")`), a `$d` violation (`DistinctVariable`), or a citation missing the substitution for one of its variables (`While building proof using ax-mp: No substitution for wph`).

When the theorem cited by an `apply` does not fit its goal, the message shows both, the first place where they differ, and where that `apply` is, from the outermost one:
```
Failure: UnificationFailed: ax-1 concludes ( &W1 -> ( &W2 -> &W1 ) ), which does not match the goal ( ps -> ch ); first difference: ( &W2 -> ps ) against ch; path: syl hypothesis 2 > ax-1
```
Metavariables in the theorem's conclusion are the variables that nothing determined yet. The first difference takes into account what matching the parts before it determined (here, `&W1` is `ps`). An `apply` inside a `try`, `match` or `find` that fails as a whole is not described: the failure is then the one of the `try` (`NoMatchFound`).

Errors while loading the database or the script are reported with the file and a diagnostic, and Rumm exits with status 1. It also does when a proof of the script fails, once all of them have run.

## Theorems

"Constant" theorems are refered to by their name in the loaded database, prefixed with a tilde sign `~`. For example,
```
~syl
```
Refers to the `syl` theorem of the loaded database.

Variable theorems are referred to by identifiers with the "approximately equal" sign `≈` prefix (two tildes).


## Formulas

A constant formula is written within dollar signs `$`. For example,
```
$ ( 1 + 1 ) = 2 $
```
Such constant formulas must be syntactically correct for the loaded database.

Variable formulas are referred to by identifiers with the plus sign `+` prefix.

---

### **The `goal` generic formula**

This resolves to the current goal.
```
goal
```

---

### **The `statement` generic formula**

This resolves to the provided theorem's final statement.
```
statement <statement>
```

For example, this would resolve to `( ph -> ch )`:
```
statement ~syl
```
---

### **The substitution `s/` keyword**
The substitution keyword replaces a subformula inside a formula with another formula.

```
s/ <formula> / <formula> / <formula>
```

The first formula is the subformula that we want to replace, while the second formula is the replacement of the first formula. The third formula is the expression where the replacement is applied.

In the following example, the wff formula `( ph -> ps )` is substituted with `ph` in `$ A. x ( ph -> ps ) $`, therefore resulting in `$ A. x ph $`, which is what is needed to prove [~stdpc5v](https://us.metamath.org/mpeuni/stdpc5v.html).

```
proof ~stdpc5v
{ apply ~syl5
    { apply ~ax-5 }
    { apply ~alim }
    with ~wps s/ $ ( ph -> ps ) $ / $ ph $ / $ A. x ( ph -> ps ) $
}
```
This feature is particularly useful when the full formula is not known:
```
proof ~stdpc5v
{ match goal
    $ ( A. x &W1 -> &W2 ) $
    { apply ~syl5
        { apply ~ax-5 }
        { apply ~alim }
        with ~wps s/ $ &W1 $ / $ ph $ / $ A. x &W1 $
    }
}
```
The metvariable `&W1` holds a wff expression determined by the match tactic, which can be subsequently extracted and replaced with the `s/` keyword as shown above.

---
