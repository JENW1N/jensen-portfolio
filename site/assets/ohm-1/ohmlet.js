// Ohmlet's own solver, 555 model, breadboard, parts and wire router (github.com/JENW1N/ohmlet), bundled for this scene.
import * as THREE from '../../lib/three/three.module.min.js';
const $1=(()=>{
const E = (e)=>e;
const CATALOG = {
    resistor: E({
        type: 'resistor',
        label: 'Resistor',
        category: 'passive',
        placement: 'leads',
        pins: [
            'p1',
            'p2'
        ],
        params: [
            {
                key: 'resistance',
                label: 'Resistance',
                kind: 'number',
                default: 1000,
                min: 0.1,
                max: 1e8,
                unit: 'Ω'
            }
        ],
        sim: {
            kind: 'device',
            model: 'resistor'
        },
        visual: {
            shape: 'resistor'
        },
        doc: 'Basic resistor. Two leads, place each lead in any hole. Always put 220Ω–1kΩ in series with every LED.'
    }),
    capacitor: E({
        type: 'capacitor',
        label: 'Capacitor',
        category: 'passive',
        placement: 'leads',
        pins: [
            'p1',
            'p2'
        ],
        params: [
            {
                key: 'capacitance',
                label: 'Capacitance',
                kind: 'number',
                default: 1e-5,
                min: 1e-12,
                max: 1,
                unit: 'F'
            },
            {
                key: 'polarized',
                label: 'Polarized (electrolytic)',
                kind: 'boolean',
                default: false
            }
        ],
        sim: {
            kind: 'device',
            model: 'capacitor'
        },
        visual: {
            shape: 'capacitor'
        },
        doc: 'Capacitor. For polarized (electrolytic) caps, p1 is +, p2 is −. Timing for a 555: t ≈ 1.1·R·C.'
    }),
    inductor: E({
        type: 'inductor',
        label: 'Inductor',
        category: 'passive',
        placement: 'leads',
        pins: [
            'p1',
            'p2'
        ],
        params: [
            {
                key: 'inductance',
                label: 'Inductance',
                kind: 'number',
                default: 0.01,
                min: 1e-9,
                max: 100,
                unit: 'H'
            }
        ],
        sim: {
            kind: 'device',
            model: 'inductor'
        },
        visual: {
            shape: 'inductor'
        },
        doc: 'Inductor (coil). Two leads.'
    }),
    potentiometer: E({
        type: 'potentiometer',
        label: 'Potentiometer',
        category: 'passive',
        placement: 'leads',
        pins: [
            'ccw',
            'wiper',
            'cw'
        ],
        params: [
            {
                key: 'resistance',
                label: 'Total resistance',
                kind: 'number',
                default: 10000,
                min: 100,
                max: 1e6,
                unit: 'Ω'
            },
            {
                key: 'position',
                label: 'Position',
                kind: 'number',
                default: 0.5,
                min: 0,
                max: 1,
                step: 0.01,
                runtime: true
            }
        ],
        bodyFootprint: {
            dCols: [
                -1,
                1
            ],
            rows: [
                'e',
                'f',
                'g'
            ]
        },
        sim: {
            kind: 'device',
            model: 'potentiometer'
        },
        visual: {
            shape: 'pot'
        },
        doc: 'Potentiometer with 3 leads: ccw end, wiper, cw end. The user can turn the knob while the simulation runs. Its wide body overhangs neighboring holes (one column left/right of the outer leads, one row above/below) — leave those holes empty.'
    }),
    photoresistor: E({
        type: 'photoresistor',
        label: 'Photoresistor (LDR)',
        category: 'passive',
        placement: 'leads',
        pins: [
            'p1',
            'p2'
        ],
        params: [
            {
                key: 'light',
                label: 'Light level',
                kind: 'number',
                default: 0.5,
                min: 0,
                max: 1,
                step: 0.01,
                runtime: true
            }
        ],
        sim: {
            kind: 'device',
            model: 'photoresistor'
        },
        visual: {
            shape: 'ldr'
        },
        doc: 'Light-dependent resistor: ~200kΩ in the dark down to ~200Ω in bright light. The user can change the light level slider while simulating — great for night-light circuits.'
    }),
    diode: E({
        type: 'diode',
        label: 'Diode (1N4148)',
        category: 'semiconductor',
        placement: 'leads',
        pins: [
            'anode',
            'cathode'
        ],
        sim: {
            kind: 'device',
            model: 'diode'
        },
        visual: {
            shape: 'diode'
        },
        doc: 'Small-signal silicon diode. Conducts anode→cathode with ~0.7V drop.'
    }),
    led: E({
        type: 'led',
        label: 'LED',
        category: 'semiconductor',
        placement: 'leads',
        pins: [
            'anode',
            'cathode'
        ],
        params: [
            {
                key: 'color',
                label: 'Color',
                kind: 'select',
                default: 'red',
                options: [
                    'red',
                    'green',
                    'yellow',
                    'blue',
                    'white'
                ]
            }
        ],
        sim: {
            kind: 'device',
            model: 'led'
        },
        visual: {
            shape: 'led'
        },
        doc: 'LED. Anode (+) to the higher potential through a series resistor (220Ω–1kΩ); cathode (−) toward ground. Sustained current above 30mA burns it out permanently.'
    }),
    npn: E({
        type: 'npn',
        label: 'NPN transistor (2N3904)',
        category: 'semiconductor',
        placement: 'leads',
        pins: [
            'emitter',
            'base',
            'collector'
        ],
        sim: {
            kind: 'device',
            model: 'npn'
        },
        visual: {
            shape: 'to92'
        },
        doc: 'NPN BJT, pin order emitter/base/collector (2N3904 flat side facing you: E-B-C). Drive the base through a resistor (1k–10k).'
    }),
    pnp: E({
        type: 'pnp',
        label: 'PNP transistor (2N3906)',
        category: 'semiconductor',
        placement: 'leads',
        pins: [
            'emitter',
            'base',
            'collector'
        ],
        sim: {
            kind: 'device',
            model: 'pnp'
        },
        visual: {
            shape: 'to92'
        },
        doc: 'PNP BJT, pin order emitter/base/collector.'
    }),
    nmos: E({
        type: 'nmos',
        label: 'N-MOSFET (2N7000)',
        category: 'semiconductor',
        placement: 'leads',
        pins: [
            'source',
            'gate',
            'drain'
        ],
        sim: {
            kind: 'device',
            model: 'nmos'
        },
        visual: {
            shape: 'to92'
        },
        doc: 'Small N-channel MOSFET, pin order source/gate/drain. Vth ≈ 2V.'
    }),
    pushbutton: E({
        type: 'pushbutton',
        label: 'Pushbutton (tactile)',
        category: 'switch',
        placement: 'footprint',
        pins: [
            'A1',
            'A2',
            'B1',
            'B2'
        ],
        footprintOffsets: [
            {
                dCol: 0,
                row: 'f'
            },
            {
                dCol: 0,
                row: 'e'
            },
            {
                dCol: 2,
                row: 'f'
            },
            {
                dCol: 2,
                row: 'e'
            }
        ],
        internalBridges: [
            [
                'A1',
                'A2'
            ],
            [
                'B1',
                'B2'
            ]
        ],
        params: [
            {
                key: 'pressed',
                label: 'Pressed',
                kind: 'boolean',
                default: false,
                runtime: true
            }
        ],
        bodyFootprint: {
            dCols: [
                0,
                2
            ],
            rows: [
                'e',
                'f'
            ]
        },
        sim: {
            kind: 'device',
            model: 'pushbutton'
        },
        visual: {
            shape: 'button'
        },
        doc: 'Momentary tactile button straddling the center channel. `at` = hole for pin A1 (row f). Occupies columns at and at+2 in rows e and f. A-side and B-side connect while pressed. A1/A2 are internally joined, as are B1/B2. The body also covers the middle column (at+1, rows e and f) — leave those two holes empty.'
    }),
    slide_switch: E({
        type: 'slide_switch',
        label: 'Slide switch (SPDT)',
        category: 'switch',
        placement: 'leads',
        pins: [
            'a',
            'common',
            'b'
        ],
        params: [
            {
                key: 'state',
                label: 'Position',
                kind: 'select',
                default: 'a',
                options: [
                    'a',
                    'b'
                ],
                runtime: true
            }
        ],
        sim: {
            kind: 'device',
            model: 'slide_switch'
        },
        visual: {
            shape: 'slide'
        },
        doc: 'SPDT slide switch with 3 leads: the common connects to lead a or lead b depending on the slider position. User-togglable during simulation.'
    }),
    dip_switch_8: E({
        type: 'dip_switch_8',
        label: 'DIP switch ×8',
        category: 'switch',
        placement: 'dip',
        pins: [
            '1A',
            '2A',
            '3A',
            '4A',
            '5A',
            '6A',
            '7A',
            '8A',
            '8B',
            '7B',
            '6B',
            '5B',
            '4B',
            '3B',
            '2B',
            '1B'
        ],
        params: [
            {
                key: 'on',
                label: 'Switch states (1=on)',
                kind: 'text',
                default: '00000000',
                runtime: true
            }
        ],
        bodyFootprint: {
            dCols: [
                0,
                7
            ],
            rows: [
                'e',
                'f'
            ]
        },
        sim: {
            kind: 'device',
            model: 'dip_switch_8'
        },
        visual: {
            shape: 'dipswitch'
        },
        doc: 'Eight independent switches in a DIP-16 package. Switch n connects pin nA to pin nB when on. Perfect for setting BCD digit inputs by hand.'
    }),
    power_supply: E({
        type: 'power_supply',
        label: 'DC power supply',
        category: 'power',
        placement: 'offboard',
        pins: [
            '+',
            '-'
        ],
        params: [
            {
                key: 'voltage',
                label: 'Voltage',
                kind: 'number',
                default: 5,
                min: 0,
                max: 15,
                step: 0.1,
                unit: 'V',
                runtime: true
            }
        ],
        sim: {
            kind: 'device',
            model: 'power_supply'
        },
        visual: {
            shape: 'psu'
        },
        doc: 'Adjustable bench DC supply, off-board. Wire its terminals ("ID:+" and "ID:-") to the power rails, e.g. {"from":"PS1:+","to":"top+0"}. Its "-" terminal defines circuit ground. Every circuit needs exactly one.'
    }),
    function_generator: E({
        type: 'function_generator',
        label: 'Function generator',
        category: 'power',
        placement: 'offboard',
        pins: [
            'out',
            'gnd'
        ],
        params: [
            {
                key: 'waveform',
                label: 'Waveform',
                kind: 'select',
                default: 'square',
                options: [
                    'sine',
                    'square',
                    'triangle'
                ],
                runtime: true
            },
            {
                key: 'frequency',
                label: 'Frequency',
                kind: 'number',
                default: 1,
                min: 0.01,
                max: 100000,
                unit: 'Hz',
                runtime: true
            },
            {
                key: 'amplitude',
                label: 'Amplitude (peak)',
                kind: 'number',
                default: 2.5,
                min: 0,
                max: 10,
                step: 0.1,
                unit: 'V',
                runtime: true
            },
            {
                key: 'offset',
                label: 'DC offset',
                kind: 'number',
                default: 2.5,
                min: -10,
                max: 10,
                step: 0.1,
                unit: 'V',
                runtime: true
            }
        ],
        sim: {
            kind: 'device',
            model: 'function_generator'
        },
        visual: {
            shape: 'fungen'
        },
        doc: 'Off-board signal source: out = offset + amplitude·wave(2π·f·t). Wire "ID:out" and "ID:gnd". Tie gnd to the supply ground rail.'
    }),
    seven_segment: E({
        type: 'seven_segment',
        label: '7-segment display',
        category: 'display',
        placement: 'dip',
        pins: [
            'E',
            'D',
            'COM1',
            'C',
            'DP',
            'B',
            'A',
            'COM2',
            'F',
            'G'
        ],
        internalBridges: [
            [
                'COM1',
                'COM2'
            ]
        ],
        bodyFootprint: {
            dCols: [
                0,
                4
            ],
            rows: [
                'e',
                'f'
            ]
        },
        sim: {
            kind: 'device',
            model: 'seven_segment'
        },
        visual: {
            shape: 'sevenseg'
        },
        doc: 'Common-cathode single-digit 7-segment display (DIP-10, straddles the channel; `at` = pin E hole in row f). Segment pins A–G and DP are LED anodes (~2V forward); wire COM1 or COM2 to ground. Use series resistors on segment lines, or a CD4511/CD4026 driver.'
    }),
    buzzer: E({
        type: 'buzzer',
        label: 'Buzzer',
        category: 'display',
        placement: 'leads',
        pins: [
            'p1',
            'p2'
        ],
        sim: {
            kind: 'device',
            model: 'buzzer'
        },
        visual: {
            shape: 'buzzer'
        },
        doc: 'Simple buzzer (~300Ω load). Sounds when more than ~1V is applied (p1 positive).'
    }),
    ne555: E({
        type: 'ne555',
        label: 'NE555 timer',
        category: 'ic',
        placement: 'dip',
        pins: [
            'GND',
            'TRIG',
            'OUT',
            'RESET',
            'CTRL',
            'THRES',
            'DISCH',
            'VCC'
        ],
        sim: {
            kind: 'chip',
            model: 'ne555'
        },
        visual: {
            shape: 'dip'
        },
        bodyFootprint: 'auto',
        doc: 'Classic 555 timer (DIP-8). Astable blinker: R_A from VCC to DISCH, R_B from DISCH to THRES, C from THRES to GND, tie TRIG to THRES, RESET to VCC. f ≈ 1.44/((R_A+2·R_B)·C). OUT drives loads directly.'
    }),
    lm358: E({
        type: 'lm358',
        label: 'LM358 dual op-amp',
        category: 'ic',
        placement: 'dip',
        pins: [
            'OUT1',
            'IN1-',
            'IN1+',
            'GND',
            'IN2+',
            'IN2-',
            'OUT2',
            'VCC'
        ],
        sim: {
            kind: 'chip',
            model: 'lm358'
        },
        visual: {
            shape: 'dip'
        },
        bodyFootprint: 'auto',
        doc: 'Dual single-supply op-amp (DIP-8). Output swings from 0V to about VCC−1.2V. Use as comparator or amplifier.'
    }),
    sn7400: E({
        type: 'sn7400',
        label: '7400 quad NAND',
        category: 'ic',
        placement: 'dip',
        pins: [
            '1A',
            '1B',
            '1Y',
            '2A',
            '2B',
            '2Y',
            'GND',
            '3Y',
            '3A',
            '3B',
            '4Y',
            '4A',
            '4B',
            'VCC'
        ],
        sim: {
            kind: 'chip',
            model: 'sn7400'
        },
        visual: {
            shape: 'dip'
        },
        bodyFootprint: 'auto',
        doc: 'Quad 2-input NAND gates (DIP-14). Gate n: inputs nA,nB → output nY. Power VCC (pin 14) and GND (pin 7) must be wired.'
    }),
    sn7404: E({
        type: 'sn7404',
        label: '7404 hex inverter',
        category: 'ic',
        placement: 'dip',
        pins: [
            '1A',
            '1Y',
            '2A',
            '2Y',
            '3A',
            '3Y',
            'GND',
            '4Y',
            '4A',
            '5Y',
            '5A',
            '6Y',
            '6A',
            'VCC'
        ],
        sim: {
            kind: 'chip',
            model: 'sn7404'
        },
        visual: {
            shape: 'dip'
        },
        bodyFootprint: 'auto',
        doc: 'Six independent inverters (DIP-14). nY = NOT nA.'
    }),
    sn7408: E({
        type: 'sn7408',
        label: '7408 quad AND',
        category: 'ic',
        placement: 'dip',
        pins: [
            '1A',
            '1B',
            '1Y',
            '2A',
            '2B',
            '2Y',
            'GND',
            '3Y',
            '3A',
            '3B',
            '4Y',
            '4A',
            '4B',
            'VCC'
        ],
        sim: {
            kind: 'chip',
            model: 'sn7408'
        },
        visual: {
            shape: 'dip'
        },
        bodyFootprint: 'auto',
        doc: 'Quad 2-input AND gates (DIP-14).'
    }),
    sn7432: E({
        type: 'sn7432',
        label: '7432 quad OR',
        category: 'ic',
        placement: 'dip',
        pins: [
            '1A',
            '1B',
            '1Y',
            '2A',
            '2B',
            '2Y',
            'GND',
            '3Y',
            '3A',
            '3B',
            '4Y',
            '4A',
            '4B',
            'VCC'
        ],
        sim: {
            kind: 'chip',
            model: 'sn7432'
        },
        visual: {
            shape: 'dip'
        },
        bodyFootprint: 'auto',
        doc: 'Quad 2-input OR gates (DIP-14).'
    }),
    sn7486: E({
        type: 'sn7486',
        label: '7486 quad XOR',
        category: 'ic',
        placement: 'dip',
        pins: [
            '1A',
            '1B',
            '1Y',
            '2A',
            '2B',
            '2Y',
            'GND',
            '3Y',
            '3A',
            '3B',
            '4Y',
            '4A',
            '4B',
            'VCC'
        ],
        sim: {
            kind: 'chip',
            model: 'sn7486'
        },
        visual: {
            shape: 'dip'
        },
        bodyFootprint: 'auto',
        doc: 'Quad 2-input XOR gates (DIP-14).'
    }),
    sn7474: E({
        type: 'sn7474',
        label: '7474 dual D flip-flop',
        category: 'ic',
        placement: 'dip',
        pins: [
            '1CLR',
            '1D',
            '1CLK',
            '1PRE',
            '1Q',
            '1QN',
            'GND',
            '2QN',
            '2Q',
            '2PRE',
            '2CLK',
            '2D',
            '2CLR',
            'VCC'
        ],
        sim: {
            kind: 'chip',
            model: 'sn7474'
        },
        visual: {
            shape: 'dip'
        },
        bodyFootprint: 'auto',
        doc: 'Dual D flip-flop with async preset/clear, rising-edge clock (DIP-14). CLR and PRE are active-low — tie them to VCC when unused. Tie QN back to D for a divide-by-2 toggle.'
    }),
    cd4017: E({
        type: 'cd4017',
        label: 'CD4017 decade counter',
        category: 'ic',
        placement: 'dip',
        pins: [
            'Q5',
            'Q1',
            'Q0',
            'Q2',
            'Q6',
            'Q7',
            'Q3',
            'VSS',
            'Q8',
            'Q4',
            'Q9',
            'CO',
            'INH',
            'CLK',
            'RST',
            'VDD'
        ],
        sim: {
            kind: 'chip',
            model: 'cd4017'
        },
        visual: {
            shape: 'dip'
        },
        bodyFootprint: 'auto',
        doc: 'Johnson decade counter (DIP-16): one of Q0–Q9 goes high in sequence on each rising CLK edge. Tie INH and RST to GND for free running. Great for LED chasers.'
    }),
    cd4026: E({
        type: 'cd4026',
        label: 'CD4026 counter + 7-seg driver',
        category: 'ic',
        placement: 'dip',
        pins: [
            'CLK',
            'INH',
            'DEI',
            'DEO',
            'CO',
            'F',
            'G',
            'VSS',
            'D',
            'A',
            'E',
            'B',
            'C',
            'UCS',
            'RST',
            'VDD'
        ],
        sim: {
            kind: 'chip',
            model: 'cd4026'
        },
        visual: {
            shape: 'dip'
        },
        bodyFootprint: 'auto',
        doc: 'Decade counter with direct 7-segment outputs A–G (DIP-16) — drives a common-cathode display through ~330Ω resistors. CO emits one pulse per 10 counts (chain it to the next digit CLK). Tie DEI to VDD, INH and RST to GND.'
    }),
    cd4511: E({
        type: 'cd4511',
        label: 'CD4511 BCD→7-seg latch/decoder',
        category: 'ic',
        placement: 'dip',
        pins: [
            'B',
            'C',
            'LT',
            'BL',
            'LE',
            'D',
            'A',
            'VSS',
            'E_SEG',
            'D_SEG',
            'C_SEG',
            'B_SEG',
            'A_SEG',
            'G_SEG',
            'F_SEG',
            'VDD'
        ],
        sim: {
            kind: 'chip',
            model: 'cd4511'
        },
        visual: {
            shape: 'dip'
        },
        bodyFootprint: 'auto',
        doc: 'BCD-to-7-segment latch/decoder/driver (DIP-16) for common-cathode displays. BCD in on A(lsb) B C D(msb); segment outputs *_SEG drive the display through ~330Ω resistors. Tie LT and BL to VDD, LE to GND for transparent display. To show a fixed digit, tie A–D to VDD/GND in its BCD pattern — ideal for hardwired date displays.'
    }),
    sn74193: E({
        type: 'sn74193',
        label: '74193 4-bit up/down counter',
        category: 'ic',
        placement: 'dip',
        pins: [
            'B',
            'QB',
            'QA',
            'DOWN',
            'UP',
            'QC',
            'QD',
            'GND',
            'D',
            'C',
            'LOAD',
            'CO',
            'BO',
            'CLR',
            'A',
            'VCC'
        ],
        sim: {
            kind: 'chip',
            model: 'sn74193'
        },
        visual: {
            shape: 'dip'
        },
        bodyFootprint: 'auto',
        doc: 'Presettable 4-bit binary up/down counter (DIP-16). Rising edge on UP counts up (hold DOWN high), on DOWN counts down (hold UP high). LOAD (active low) presets QA–QD from inputs A–D; CLR high resets to 0.'
    }),
    cd4040: E({
        type: 'cd4040',
        label: 'CD4040 12-bit ripple counter',
        category: 'ic',
        placement: 'dip',
        pins: [
            'Q12',
            'Q6',
            'Q5',
            'Q7',
            'Q4',
            'Q3',
            'Q2',
            'VSS',
            'Q1',
            'CLK',
            'RST',
            'Q9',
            'Q8',
            'Q10',
            'Q11',
            'VDD'
        ],
        sim: {
            kind: 'chip',
            model: 'cd4040'
        },
        visual: {
            shape: 'dip'
        },
        bodyFootprint: 'auto',
        doc: '12-stage binary ripple counter (DIP-16), advances on the FALLING edge of CLK. Qn toggles at CLK/2^n — chain after a 555 to divide a fast clock down to ~1Hz. RST high clears.'
    }),
    scope_probe: E({
        type: 'scope_probe',
        label: 'Oscilloscope probe',
        category: 'instrument',
        placement: 'probe',
        pins: [
            'tip'
        ],
        params: [
            {
                key: 'channel',
                label: 'Channel',
                kind: 'number',
                default: 1,
                min: 1,
                max: 4,
                step: 1
            }
        ],
        sim: {
            kind: 'probe'
        },
        visual: {
            shape: 'probe'
        },
        doc: 'Oscilloscope probe: place its single hole on any net to plot that voltage on the scope panel (channels 1–4).'
    })
};
function getEntry(type) {
    return CATALOG[type];
}
function paramDefault(entry, key) {
    return entry.params?.find((p)=>p.key === key)?.default;
}
function paramOf(params, entry, key) {
    return params?.[key] ?? paramDefault(entry, key);
}

return {CATALOG,getEntry,paramDefault,paramOf}})();
const $5=(()=>{
const registry = new Map();
function registerChip(model, factory) {
    registry.set(model, factory);
}
function createChip(model, comp) {
    const f = registry.get(model);
    return f ? f(comp) : null;
}
function registeredChips() {
    return [
        ...registry.keys()
    ];
}
const PUSH_PULL_ROUT = 50;
const OPEN_DRAIN_ROUT = 25;
const MIN_SUPPLY = 2;
function supplyOf(ctx, vccPin) {
    const v = ctx.readPin(vccPin);
    return Number.isNaN(v) ? 0 : v;
}
function readLogic(ctx, pin, vdd) {
    const v = ctx.readPin(pin);
    if (Number.isNaN(v)) return false;
    return v > 0.5 * vdd;
}
function driveLogic(ctx, pin, high, vdd) {
    ctx.drivePin(pin, {
        v: high ? vdd : 0,
        rout: PUSH_PULL_ROUT
    });
}

return {registerChip,createChip,registeredChips,PUSH_PULL_ROUT,OPEN_DRAIN_ROUT,MIN_SUPPLY,supplyOf,readLogic,driveLogic}})();
const $4=(()=>{
const {registerChip,supplyOf,readLogic,driveLogic,MIN_SUPPLY}=$5;
const QUAD_UNITS = [
    1,
    2,
    3,
    4
];
const HEX_UNITS = [
    1,
    2,
    3,
    4,
    5,
    6
];
function registerQuadGate(model, op) {
    registerChip(model, (comp)=>{
        const levels = {};
        return {
            comp,
            step (ctx) {
                const vdd = supplyOf(ctx, 'VCC');
                if (vdd < MIN_SUPPLY) {
                    for (const n of QUAD_UNITS)ctx.drivePin(`${n}Y`, null);
                    return;
                }
                for (const n of QUAD_UNITS){
                    const a = readLogic(ctx, `${n}A`, vdd);
                    const b = readLogic(ctx, `${n}B`, vdd);
                    const y = op(a, b);
                    levels[`${n}Y`] = y;
                    driveLogic(ctx, `${n}Y`, y, vdd);
                }
            },
            outputs () {
                return {
                    ...levels
                };
            }
        };
    });
}
registerQuadGate('sn7400', (a, b)=>!(a && b));
registerQuadGate('sn7408', (a, b)=>a && b);
registerQuadGate('sn7432', (a, b)=>a || b);
registerQuadGate('sn7486', (a, b)=>a !== b);
registerChip('sn7404', (comp)=>{
    const levels = {};
    return {
        comp,
        step (ctx) {
            const vdd = supplyOf(ctx, 'VCC');
            if (vdd < MIN_SUPPLY) {
                for (const n of HEX_UNITS)ctx.drivePin(`${n}Y`, null);
                return;
            }
            for (const n of HEX_UNITS){
                const y = !readLogic(ctx, `${n}A`, vdd);
                levels[`${n}Y`] = y;
                driveLogic(ctx, `${n}Y`, y, vdd);
            }
        },
        outputs () {
            return {
                ...levels
            };
        }
    };
});

return {}})();
const $6=(()=>{
const {registerChip,supplyOf,readLogic,driveLogic,MIN_SUPPLY}=$5;
registerChip('sn7474', (comp)=>{
    const units = [
        {
            n: 1,
            q: false,
            prevClk: false
        },
        {
            n: 2,
            q: false,
            prevClk: false
        }
    ];
    const levels = {};
    return {
        comp,
        step (ctx) {
            const vdd = supplyOf(ctx, 'VCC');
            if (vdd < MIN_SUPPLY) {
                for (const u of units){
                    ctx.drivePin(`${u.n}Q`, null);
                    ctx.drivePin(`${u.n}QN`, null);
                }
                return;
            }
            for (const u of units){
                const clrLow = !readLogic(ctx, `${u.n}CLR`, vdd);
                const preLow = !readLogic(ctx, `${u.n}PRE`, vdd);
                const clk = readLogic(ctx, `${u.n}CLK`, vdd);
                const rising = clk && !u.prevClk;
                u.prevClk = clk;
                if (clrLow) {
                    u.q = false;
                } else if (preLow) {
                    u.q = true;
                } else if (rising) {
                    u.q = readLogic(ctx, `${u.n}D`, vdd);
                }
                levels[`${u.n}Q`] = u.q;
                levels[`${u.n}QN`] = !u.q;
                driveLogic(ctx, `${u.n}Q`, u.q, vdd);
                driveLogic(ctx, `${u.n}QN`, !u.q, vdd);
            }
        },
        outputs () {
            return {
                ...levels
            };
        }
    };
});

return {}})();
const $7=(()=>{
const {registerChip,supplyOf,MIN_SUPPLY,OPEN_DRAIN_ROUT}=$5;
const CTRL_ROUT = 3333;
const RESET_THRESHOLD = 0.7;
const OUT_ROUT = 10;
registerChip('ne555', (comp)=>{
    let latch = false;
    return {
        comp,
        step (ctx) {
            const vcc = supplyOf(ctx, 'VCC');
            if (vcc < MIN_SUPPLY) {
                ctx.drivePin('OUT', null);
                ctx.drivePin('DISCH', null);
                ctx.drivePin('CTRL', null);
                return;
            }
            const twoThirds = 2 / 3 * vcc;
            ctx.drivePin('CTRL', {
                v: twoThirds,
                rout: CTRL_ROUT
            });
            const vCtrl = ctx.readPin('CTRL');
            let vref = twoThirds;
            if (!Number.isNaN(vCtrl) && Math.abs(vCtrl - twoThirds) > 0.2) vref = vCtrl;
            const vReset = ctx.readPin('RESET');
            const resetAsserted = !Number.isNaN(vReset) && vReset < RESET_THRESHOLD;
            const vTrig = ctx.readPin('TRIG');
            const vThres = ctx.readPin('THRES');
            if (resetAsserted) {
                latch = false;
            } else if (!Number.isNaN(vTrig) && vTrig < vref / 2) {
                latch = true;
            } else if (!Number.isNaN(vThres) && vThres > vref) {
                latch = false;
            }
            ctx.drivePin('OUT', latch ? {
                v: Math.max(vcc - 0.5, 0),
                rout: OUT_ROUT
            } : {
                v: 0.1,
                rout: OUT_ROUT
            });
            ctx.drivePin('DISCH', latch ? null : {
                v: 0,
                rout: OPEN_DRAIN_ROUT
            });
        },
        outputs () {
            return {
                OUT: latch,
                DISCH: latch
            };
        }
    };
});

return {}})();
const $8=(()=>{
const {registerChip,supplyOf,MIN_SUPPLY,PUSH_PULL_ROUT}=$5;
const A_OL = 1e5;
const SLEW_RATE = 0.5e6;
const V_OUT_LOW = 0.02;
const V_OUT_DROP = 1.2;
const MIN_DV = 1e-7;
const H_MAX = 100;
const H_MIX = 0.5;
const SLOW_LAG = 8;
const DELTA_MIN = 0.05;
const DELTA_GROW = 1.5;
const DELTA_SHRINK = 0.5;
function readVolt(ctx, pin) {
    const v = ctx.readPin(pin);
    return Number.isNaN(v) ? 0 : v;
}
registerChip('lm358', (comp)=>{
    const mkUnit = (n)=>({
            out: `OUT${n}`,
            inp: `IN${n}+`,
            inm: `IN${n}-`,
            vout: V_OUT_LOW,
            prevVout: V_OUT_LOW,
            prevVm: NaN,
            h: 0,
            hSlow: 0,
            histVout: new Array(SLOW_LAG).fill(V_OUT_LOW),
            histVm: new Array(SLOW_LAG).fill(0),
            histIdx: 0,
            histFill: 0,
            delta: 1,
            lastSign: 0
        });
    const units = [
        mkUnit(1),
        mkUnit(2)
    ];
    const levels = {};
    return {
        comp,
        step (ctx) {
            const vcc = supplyOf(ctx, 'VCC');
            if (vcc < MIN_SUPPLY) {
                for (const u of units)ctx.drivePin(u.out, null);
                return;
            }
            const lo = V_OUT_LOW;
            const hi = Math.max(vcc - V_OUT_DROP, lo);
            const slewMax = SLEW_RATE * ctx.dt;
            for (const u of units){
                const vp = readVolt(ctx, u.inp);
                const vm = readVolt(ctx, u.inm);
                const dvo = u.vout - u.prevVout;
                if (!Number.isNaN(u.prevVm) && Math.abs(dvo) > MIN_DV) {
                    const raw = (vm - u.prevVm) / dvo;
                    const est = raw > 0 ? Math.min(raw, H_MAX) : 0;
                    u.h += H_MIX * (est - u.h);
                }
                if (u.histFill >= SLOW_LAG) {
                    const oldVout = u.histVout[u.histIdx];
                    const oldVm = u.histVm[u.histIdx];
                    const dvoS = u.vout - oldVout;
                    if (Math.abs(dvoS) > MIN_DV) {
                        const raw = (vm - oldVm) / dvoS;
                        u.hSlow = raw > 0 ? Math.min(raw, H_MAX) : 0;
                    }
                }
                u.histVout[u.histIdx] = u.vout;
                u.histVm[u.histIdx] = vm;
                u.histIdx = (u.histIdx + 1) % SLOW_LAG;
                if (u.histFill < SLOW_LAG) u.histFill++;
                const h = Math.max(u.h, u.hSlow);
                const x = (A_OL * (vp - vm) + A_OL * h * u.vout) / (1 + A_OL * h);
                const target = Math.min(Math.max(x, lo), hi);
                const err = target - u.vout;
                const sign = err > 0 ? 1 : err < 0 ? -1 : 0;
                if (sign !== 0) {
                    if (u.lastSign !== 0 && sign !== u.lastSign) {
                        u.delta = Math.max(u.delta * DELTA_SHRINK, DELTA_MIN);
                    } else {
                        u.delta = Math.min(u.delta * DELTA_GROW, slewMax);
                    }
                    u.lastSign = sign;
                }
                const move = sign * Math.min(Math.abs(err), u.delta, slewMax);
                u.prevVout = u.vout;
                u.prevVm = vm;
                u.vout = Math.min(Math.max(u.vout + move, lo), hi);
                ctx.drivePin(u.out, {
                    v: u.vout,
                    rout: PUSH_PULL_ROUT
                });
                levels[u.out] = u.vout > 0.5 * vcc;
            }
        },
        outputs () {
            return {
                ...levels
            };
        }
    };
});

return {}})();
const $3=(()=>{

return {}})();
const $10=(()=>{
const {MIN_SUPPLY,driveLogic,readLogic,registerChip,supplyOf}=$5;
const CD4017_Q = [
    'Q0',
    'Q1',
    'Q2',
    'Q3',
    'Q4',
    'Q5',
    'Q6',
    'Q7',
    'Q8',
    'Q9'
];
registerChip('cd4017', (comp)=>{
    let count = 0;
    let lastClk = false;
    let primed = false;
    const out = {
        CO: false
    };
    for (const q of CD4017_Q)out[q] = false;
    return {
        comp,
        step (ctx) {
            const vdd = supplyOf(ctx, 'VDD');
            if (vdd < MIN_SUPPLY) {
                count = 0;
                lastClk = false;
                primed = false;
                for (const q of CD4017_Q){
                    out[q] = false;
                    ctx.drivePin(q, null);
                }
                out.CO = false;
                ctx.drivePin('CO', null);
                return;
            }
            const clk = readLogic(ctx, 'CLK', vdd);
            const inh = readLogic(ctx, 'INH', vdd);
            const rst = readLogic(ctx, 'RST', vdd);
            if (rst) {
                count = 0;
            } else if (primed && clk && !lastClk && !inh) {
                count = (count + 1) % 10;
            }
            lastClk = clk;
            primed = true;
            for(let i = 0; i < 10; i++){
                const hi = i === count;
                out[CD4017_Q[i]] = hi;
                driveLogic(ctx, CD4017_Q[i], hi, vdd);
            }
            const co = count < 5;
            out.CO = co;
            driveLogic(ctx, 'CO', co, vdd);
        },
        outputs () {
            return {
                ...out
            };
        }
    };
});
const CD4040_Q = [
    'Q1',
    'Q2',
    'Q3',
    'Q4',
    'Q5',
    'Q6',
    'Q7',
    'Q8',
    'Q9',
    'Q10',
    'Q11',
    'Q12'
];
registerChip('cd4040', (comp)=>{
    let count = 0;
    let lastClk = false;
    let primed = false;
    const out = {};
    for (const q of CD4040_Q)out[q] = false;
    return {
        comp,
        step (ctx) {
            const vdd = supplyOf(ctx, 'VDD');
            if (vdd < MIN_SUPPLY) {
                count = 0;
                lastClk = false;
                primed = false;
                for (const q of CD4040_Q){
                    out[q] = false;
                    ctx.drivePin(q, null);
                }
                return;
            }
            const clk = readLogic(ctx, 'CLK', vdd);
            const rst = readLogic(ctx, 'RST', vdd);
            if (rst) {
                count = 0;
            } else if (primed && !clk && lastClk) {
                count = count + 1 & 0xfff;
            }
            lastClk = clk;
            primed = true;
            for(let i = 0; i < 12; i++){
                const hi = (count >> i & 1) === 1;
                out[CD4040_Q[i]] = hi;
                driveLogic(ctx, CD4040_Q[i], hi, vdd);
            }
        },
        outputs () {
            return {
                ...out
            };
        }
    };
});
const SN74193_Q = [
    'QA',
    'QB',
    'QC',
    'QD'
];
registerChip('sn74193', (comp)=>{
    let count = 0;
    let lastUp = false;
    let lastDown = false;
    let primed = false;
    const out = {
        QA: false,
        QB: false,
        QC: false,
        QD: false,
        CO: true,
        BO: true
    };
    return {
        comp,
        step (ctx) {
            const vcc = supplyOf(ctx, 'VCC');
            if (vcc < MIN_SUPPLY) {
                count = 0;
                lastUp = false;
                lastDown = false;
                primed = false;
                for (const q of SN74193_Q){
                    out[q] = false;
                    ctx.drivePin(q, null);
                }
                out.CO = false;
                out.BO = false;
                ctx.drivePin('CO', null);
                ctx.drivePin('BO', null);
                return;
            }
            const up = readLogic(ctx, 'UP', vcc);
            const down = readLogic(ctx, 'DOWN', vcc);
            const clr = readLogic(ctx, 'CLR', vcc);
            const loadN = readLogic(ctx, 'LOAD', vcc);
            if (clr) {
                count = 0;
            } else if (!loadN) {
                count = (readLogic(ctx, 'A', vcc) ? 1 : 0) | (readLogic(ctx, 'B', vcc) ? 2 : 0) | (readLogic(ctx, 'C', vcc) ? 4 : 0) | (readLogic(ctx, 'D', vcc) ? 8 : 0);
            } else if (primed) {
                if (up && !lastUp && down) count = count + 1 & 0xf;
                else if (down && !lastDown && up) count = count - 1 & 0xf;
            }
            lastUp = up;
            lastDown = down;
            primed = true;
            for(let i = 0; i < 4; i++){
                const hi = (count >> i & 1) === 1;
                out[SN74193_Q[i]] = hi;
                driveLogic(ctx, SN74193_Q[i], hi, vcc);
            }
            const co = !(count === 15 && !up);
            const bo = !(count === 0 && !down);
            out.CO = co;
            out.BO = bo;
            driveLogic(ctx, 'CO', co, vcc);
            driveLogic(ctx, 'BO', bo, vcc);
        },
        outputs () {
            return {
                ...out
            };
        }
    };
});

return {}})();
const $11=(()=>{
const {MIN_SUPPLY,driveLogic,readLogic,registerChip,supplyOf}=$5;
const SEG_BITS = 7;
const CD4026_SEG_PINS = [
    'A',
    'B',
    'C',
    'D',
    'E',
    'F',
    'G'
];
const CD4026_FONT = [
    0x3f,
    0x06,
    0x5b,
    0x4f,
    0x66,
    0x6d,
    0x7d,
    0x07,
    0x7f,
    0x6f
];
const CD4026_AUX = [
    'DEO',
    'CO',
    'UCS'
];
registerChip('cd4026', (comp)=>{
    let count = 0;
    let lastClk = false;
    let primed = false;
    const out = {};
    for (const p of CD4026_SEG_PINS)out[p] = false;
    for (const p of CD4026_AUX)out[p] = false;
    return {
        comp,
        step (ctx) {
            const vdd = supplyOf(ctx, 'VDD');
            if (vdd < MIN_SUPPLY) {
                count = 0;
                lastClk = false;
                primed = false;
                for (const p of CD4026_SEG_PINS){
                    out[p] = false;
                    ctx.drivePin(p, null);
                }
                for (const p of CD4026_AUX){
                    out[p] = false;
                    ctx.drivePin(p, null);
                }
                return;
            }
            const clk = readLogic(ctx, 'CLK', vdd);
            const inh = readLogic(ctx, 'INH', vdd);
            const rst = readLogic(ctx, 'RST', vdd);
            const dei = readLogic(ctx, 'DEI', vdd);
            if (rst) {
                count = 0;
            } else if (primed && clk && !lastClk && !inh) {
                count = (count + 1) % 10;
            }
            lastClk = clk;
            primed = true;
            const font = CD4026_FONT[count];
            for(let i = 0; i < SEG_BITS; i++){
                const lit = dei && (font >> i & 1) === 1;
                out[CD4026_SEG_PINS[i]] = lit;
                driveLogic(ctx, CD4026_SEG_PINS[i], lit, vdd);
            }
            const deo = dei;
            const co = count < 5;
            const ucs = count !== 2;
            out.DEO = deo;
            out.CO = co;
            out.UCS = ucs;
            driveLogic(ctx, 'DEO', deo, vdd);
            driveLogic(ctx, 'CO', co, vdd);
            driveLogic(ctx, 'UCS', ucs, vdd);
        },
        outputs () {
            return {
                ...out
            };
        }
    };
});
const CD4511_SEG_PINS = [
    'A_SEG',
    'B_SEG',
    'C_SEG',
    'D_SEG',
    'E_SEG',
    'F_SEG',
    'G_SEG'
];
const CD4511_FONT = [
    0x3f,
    0x06,
    0x5b,
    0x4f,
    0x66,
    0x6d,
    0x7c,
    0x07,
    0x7f,
    0x67
];
registerChip('cd4511', (comp)=>{
    let latched = 0;
    const out = {};
    for (const p of CD4511_SEG_PINS)out[p] = false;
    return {
        comp,
        step (ctx) {
            const vdd = supplyOf(ctx, 'VDD');
            if (vdd < MIN_SUPPLY) {
                latched = 0;
                for (const p of CD4511_SEG_PINS){
                    out[p] = false;
                    ctx.drivePin(p, null);
                }
                return;
            }
            const ltN = readLogic(ctx, 'LT', vdd);
            const blN = readLogic(ctx, 'BL', vdd);
            const le = readLogic(ctx, 'LE', vdd);
            if (!le) {
                latched = (readLogic(ctx, 'A', vdd) ? 1 : 0) | (readLogic(ctx, 'B', vdd) ? 2 : 0) | (readLogic(ctx, 'C', vdd) ? 4 : 0) | (readLogic(ctx, 'D', vdd) ? 8 : 0);
            }
            let font;
            if (!ltN) font = 0x7f;
            else if (!blN) font = 0;
            else font = latched <= 9 ? CD4511_FONT[latched] : 0;
            for(let i = 0; i < SEG_BITS; i++){
                const lit = (font >> i & 1) === 1;
                out[CD4511_SEG_PINS[i]] = lit;
                driveLogic(ctx, CD4511_SEG_PINS[i], lit, vdd);
            }
        },
        outputs () {
            return {
                ...out
            };
        }
    };
});

return {}})();
const $9=(()=>{

return {}})();
const $2=(()=>{

return {}})();
const $12=(()=>{
const STRIP_ROWS = [
    'a',
    'b',
    'c',
    'd',
    'e',
    'f',
    'g',
    'h',
    'i',
    'j'
];
const RAILS = [
    'top+',
    'top-',
    'bot+',
    'bot-'
];
const BOARD_SIZES = {
    half: {
        cols: 30,
        railHoles: 25,
        label: 'Half',
        points: 400
    },
    standard: {
        cols: 63,
        railHoles: 50,
        label: 'Standard',
        points: 830
    },
    labxl: {
        cols: 126,
        railHoles: 100,
        label: 'Lab XL',
        points: 1660
    }
};
function isBoardSizeId(v) {
    return v === 'half' || v === 'standard' || v === 'labxl';
}
const MAX_BOARD_COUNT = 6;
function isBoardCount(v) {
    return typeof v === 'number' && Number.isInteger(v) && v >= 1 && v <= MAX_BOARD_COUNT;
}
const MAX_BOARD_ROWS = 4;
function isBoardRows(v) {
    return typeof v === 'number' && Number.isInteger(v) && v >= 1 && v <= MAX_BOARD_ROWS;
}
function asBoardConfig(c) {
    return typeof c === 'string' ? {
        size: c,
        count: 1
    } : c;
}
function boardRowsOf(c) {
    if (typeof c === 'string') return 1;
    return isBoardRows(c.rows) ? c.rows : 1;
}
const NUM_COLS = BOARD_SIZES.standard.cols;
const RAIL_HOLES = BOARD_SIZES.standard.railHoles;
function isRotation(v) {
    return v === 0 || v === 90 || v === 180 || v === 270;
}
function boardOf(layout) {
    return layout.board ?? 'standard';
}
function boardConfigOf(layout) {
    return {
        size: layout.board ?? 'standard',
        count: isBoardCount(layout.boardCount) ? layout.boardCount : 1,
        rows: isBoardRows(layout.boardRows) ? layout.boardRows : 1
    };
}

return {STRIP_ROWS,RAILS,BOARD_SIZES,isBoardSizeId,MAX_BOARD_COUNT,isBoardCount,MAX_BOARD_ROWS,isBoardRows,asBoardConfig,boardRowsOf,NUM_COLS,RAIL_HOLES,isRotation,boardOf,boardConfigOf}})();
const $13=(()=>{
const {Hole,HoleRef,EndpointRef,StripHole,RailHole,StripRow,STRIP_ROWS,RAILS,RailId,BOARD_SIZES,BoardSizeId,BoardConfig,asBoardConfig,boardRowsOf,isBoardSizeId,MAX_BOARD_COUNT,MAX_BOARD_ROWS,ComponentInstance,CircuitLayout}=$12;
const ROW_Z = {
    a: 3,
    b: 4,
    c: 5,
    d: 6,
    e: 7,
    f: 9,
    g: 10,
    h: 11,
    i: 12,
    j: 13
};
const RAIL_Z = {
    'top+': 0,
    'top-': 1,
    'bot-': 15,
    'bot+': 16
};
const BOARD_ROW_PITCH = 19.5;
const MAX_PRESET_COLS = Math.max(...Object.values(BOARD_SIZES).map((s)=>s.cols));
const MAX_PRESET_RAIL_HOLES = Math.max(...Object.values(BOARD_SIZES).map((s)=>s.railHoles));
const MAX_COLS = MAX_PRESET_COLS * MAX_BOARD_COUNT;
const MAX_RAIL_HOLES = MAX_PRESET_RAIL_HOLES * MAX_BOARD_COUNT;
function boardExtents(config = 'standard') {
    const { size, count } = asBoardConfig(config);
    const rows = boardRowsOf(config);
    return {
        minX: -0.5,
        maxX: BOARD_SIZES[size].cols * count + 1.5,
        minZ: -1.5,
        maxZ: 18 + (rows - 1) * BOARD_ROW_PITCH
    };
}
const BOARD_EXTENTS = boardExtents('standard');
const ROW_PREFIX_SRC = `(?:([0-${MAX_BOARD_ROWS - 1}]):)?`;
const STRIP_RE = new RegExp(`^${ROW_PREFIX_SRC}([a-j])([1-9][0-9]{0,2})$`);
const RAIL_RE = new RegExp(`^${ROW_PREFIX_SRC}(top|bot)([+-])(0|[1-9][0-9]{0,2})$`);
function parseHole(ref) {
    const s = STRIP_RE.exec(ref);
    if (s) {
        const col = parseInt(s[3], 10);
        if (col < 1 || col > MAX_COLS) return null;
        const boardRow = s[1] === undefined ? 0 : parseInt(s[1], 10);
        const row = s[2];
        return boardRow !== 0 ? {
            kind: 'strip',
            col,
            row,
            boardRow
        } : {
            kind: 'strip',
            col,
            row
        };
    }
    const r = RAIL_RE.exec(ref);
    if (r) {
        const index = parseInt(r[4], 10);
        if (index < 0 || index >= MAX_RAIL_HOLES) return null;
        const boardRow = r[1] === undefined ? 0 : parseInt(r[1], 10);
        const rail = `${r[2]}${r[3]}`;
        return boardRow !== 0 ? {
            kind: 'rail',
            rail,
            index,
            boardRow
        } : {
            kind: 'rail',
            rail,
            index
        };
    }
    return null;
}
function isHoleOnBoard(hole, config) {
    const { size, count } = asBoardConfig(config);
    const s = BOARD_SIZES[size];
    const boardRow = hole.boardRow ?? 0;
    if (boardRow < 0 || boardRow >= boardRowsOf(config)) return false;
    return hole.kind === 'strip' ? hole.col >= 1 && hole.col <= s.cols * count : hole.index >= 0 && hole.index < s.railHoles * count;
}
function formatHole(h) {
    const base = h.kind === 'strip' ? `${h.row}${h.col}` : `${h.rail}${h.index}`;
    const boardRow = h.boardRow ?? 0;
    return boardRow === 0 ? base : `${boardRow}:${base}`;
}
function isHoleRef(ref) {
    return parseHole(ref) !== null;
}
function parseTerminalRef(ref) {
    const i = ref.indexOf(':');
    if (i <= 0) return null;
    return {
        componentId: ref.slice(0, i),
        pin: ref.slice(i + 1)
    };
}
function holePosition(h) {
    const dz = (h.boardRow ?? 0) * BOARD_ROW_PITCH;
    if (h.kind === 'strip') return {
        x: h.col,
        z: ROW_Z[h.row] + dz
    };
    return {
        x: 2.5 + h.index + Math.floor(h.index / 5),
        z: RAIL_Z[h.rail] + dz
    };
}
function netIdForHole(h) {
    const prefix = (h.boardRow ?? 0) === 0 ? '' : `${h.boardRow}:`;
    if (h.kind === 'rail') return `${prefix}R:${h.rail}`;
    const half = ROW_Z[h.row] < 8 ? 'T' : 'B';
    return `${prefix}S${h.col}${half}`;
}
function netIdForTerminal(componentId, pin) {
    return `PIN:${componentId}:${pin}`;
}
function* allHoles(config = 'standard') {
    const { size, count } = asBoardConfig(config);
    const rows = boardRowsOf(config);
    const cols = BOARD_SIZES[size].cols * count;
    const railHoles = BOARD_SIZES[size].railHoles * count;
    for(let boardRow = 0; boardRow < rows; boardRow++){
        for (const row of STRIP_ROWS){
            for(let col = 1; col <= cols; col++){
                yield boardRow !== 0 ? {
                    kind: 'strip',
                    col,
                    row,
                    boardRow
                } : {
                    kind: 'strip',
                    col,
                    row
                };
            }
        }
        for (const rail of RAILS){
            for(let index = 0; index < railHoles; index++){
                yield boardRow !== 0 ? {
                    kind: 'rail',
                    rail,
                    index,
                    boardRow
                } : {
                    kind: 'rail',
                    rail,
                    index
                };
            }
        }
    }
}
function moduleOfCol(col, size) {
    return Math.floor((col - 1) / BOARD_SIZES[size].cols) + 1;
}
function moduleOfRailIndex(index, size) {
    return Math.floor(index / BOARD_SIZES[size].railHoles) + 1;
}
function moduleSeamXs(config) {
    const { size, count } = config;
    const cols = BOARD_SIZES[size].cols;
    const xs = [];
    for(let k = 1; k < count; k++)xs.push(k * cols + 0.5);
    return xs;
}
function boardRowZs(config = 'standard') {
    const rows = boardRowsOf(config);
    const zs = [];
    for(let r = 0; r < rows; r++)zs.push(r * BOARD_ROW_PITCH);
    return zs;
}
function spansSeam(holes, config) {
    if (config.count <= 1) return false;
    let module = null;
    for (const h of holes){
        if (!h || h.kind !== 'strip') continue;
        const m = moduleOfCol(h.col, config.size);
        if (module === null) module = m;
        else if (m !== module) return true;
    }
    return false;
}
function spansBoardRows(holes) {
    let boardRow = null;
    for (const h of holes){
        if (!h) continue;
        const r = h.boardRow ?? 0;
        if (boardRow === null) boardRow = r;
        else if (r !== boardRow) return true;
    }
    return false;
}
function dipHoles(at, pinCount, config = 'standard', rotation = 0) {
    const { size, count } = asBoardConfig(config);
    if (at.kind !== 'strip' || at.row !== 'f') return null;
    if (rotation === 90 || rotation === 270) return null;
    const boardRow = at.boardRow ?? 0;
    if (boardRow < 0 || boardRow >= boardRowsOf(config)) return null;
    const half = pinCount / 2;
    if (!Number.isInteger(half)) return null;
    if (at.col + half - 1 > BOARD_SIZES[size].cols * count) return null;
    const mk = (col, row)=>boardRow !== 0 ? {
            kind: 'strip',
            col,
            row,
            boardRow
        } : {
            kind: 'strip',
            col,
            row
        };
    const holes = [];
    for(let i = 0; i < half; i++)holes.push(mk(at.col + i, 'f'));
    for(let i = 0; i < half; i++)holes.push(mk(at.col + half - 1 - i, 'e'));
    if (rotation === 180) return [
        ...holes.slice(half),
        ...holes.slice(0, half)
    ];
    return holes;
}
function rotateOffsetDelta(dCol, dRow, rotation) {
    switch(rotation){
        case 0:
            return {
                dCol,
                dRow
            };
        case 90:
            return {
                dCol: -dRow || 0,
                dRow: dCol
            };
        case 180:
            return {
                dCol: -dCol || 0,
                dRow: -dRow || 0
            };
        case 270:
            return {
                dCol: dRow,
                dRow: -dCol || 0
            };
    }
}
function footprintHoles(at, offsets, config = 'standard', rotation = 0) {
    const { size, count } = asBoardConfig(config);
    if (at.kind !== 'strip') return null;
    const boardRow = at.boardRow ?? 0;
    if (boardRow < 0 || boardRow >= boardRowsOf(config)) return null;
    if (offsets.length === 0 || offsets[0].dCol !== 0) return null;
    if (rotation === 0 && offsets[0].row !== at.row) return null;
    const atRowIdx = STRIP_ROWS.indexOf(at.row);
    const anchorRowIdx = STRIP_ROWS.indexOf(offsets[0].row);
    const holes = [];
    for (const o of offsets){
        const d = rotateOffsetDelta(o.dCol, STRIP_ROWS.indexOf(o.row) - anchorRowIdx, rotation);
        const col = at.col + d.dCol;
        const rowIdx = atRowIdx + d.dRow;
        if (col < 1 || col > BOARD_SIZES[size].cols * count) return null;
        if (rowIdx < 0 || rowIdx >= STRIP_ROWS.length) return null;
        holes.push(boardRow !== 0 ? {
            kind: 'strip',
            col,
            row: STRIP_ROWS[rowIdx],
            boardRow
        } : {
            kind: 'strip',
            col,
            row: STRIP_ROWS[rowIdx]
        });
    }
    return holes;
}
function rotationOf(comp) {
    const r = comp.rotation ?? 0;
    return r === 0 || r === 90 || r === 180 || r === 270 ? r : null;
}
function componentPinHoles(comp, entry, config = 'standard') {
    switch(entry.placement){
        case 'offboard':
            return entry.pins.map(()=>null);
        case 'leads':
        case 'probe':
            {
                if (!comp.holes || comp.holes.length !== entry.pins.length) return null;
                const out = [];
                for (const ref of comp.holes){
                    const h = parseHole(ref);
                    if (!h || !isHoleOnBoard(h, config)) return null;
                    out.push(h);
                }
                return out;
            }
        case 'dip':
            {
                if (!comp.at) return null;
                const at = parseHole(comp.at);
                if (!at) return null;
                const rotation = rotationOf(comp);
                if (rotation === null) return null;
                return dipHoles(at, entry.pins.length, config, rotation);
            }
        case 'footprint':
            {
                if (!comp.at || !entry.footprintOffsets) return null;
                const at = parseHole(comp.at);
                if (!at) return null;
                const rotation = rotationOf(comp);
                if (rotation === null) return null;
                return footprintHoles(at, entry.footprintOffsets, config, rotation);
            }
    }
}
function remapLayout(layout, colDelta, rowDelta) {
    const size = BOARD_SIZES[isBoardSizeId(layout.board) ? layout.board : 'standard'];
    const railDelta = Math.round(colDelta * size.railHoles / size.cols);
    const shift = (ref)=>{
        const h = parseHole(ref);
        if (!h) return ref;
        const boardRow = (h.boardRow ?? 0) + rowDelta;
        if (h.kind === 'strip') {
            const col = h.col + colDelta;
            return formatHole(boardRow !== 0 ? {
                kind: 'strip',
                col,
                row: h.row,
                boardRow
            } : {
                kind: 'strip',
                col,
                row: h.row
            });
        }
        const index = h.index + railDelta;
        return formatHole(boardRow !== 0 ? {
            kind: 'rail',
            rail: h.rail,
            index,
            boardRow
        } : {
            kind: 'rail',
            rail: h.rail,
            index
        });
    };
    return {
        ...layout,
        components: layout.components.map((c)=>{
            const comp = {
                ...c
            };
            if (comp.holes) comp.holes = comp.holes.map(shift);
            if (comp.at !== undefined) comp.at = shift(comp.at);
            return comp;
        }),
        wires: layout.wires.map((w)=>({
                ...w,
                from: shift(w.from),
                to: shift(w.to)
            }))
    };
}
function offboardTerminalPosition(slot, pinIndex, pos) {
    const a = offboardBodyPosition(slot, pos);
    return {
        x: a.x + 2 + pinIndex * 2.5,
        z: a.z + 2
    };
}
function offboardBodyPosition(slot, pos) {
    return pos ?? {
        x: -10,
        z: 0 + slot * 7
    };
}
const OFFBOARD_BODY_HEIGHT = 4;
function offboardBodyRect(slot, pos) {
    const a = offboardBodyPosition(slot, pos);
    return {
        minX: a.x,
        maxX: a.x + 6.5,
        minZ: a.z - 2,
        maxZ: a.z + 2.5
    };
}

return {ROW_Z,RAIL_Z,BOARD_ROW_PITCH,boardExtents,BOARD_EXTENTS,parseHole,isHoleOnBoard,formatHole,isHoleRef,parseTerminalRef,holePosition,netIdForHole,netIdForTerminal,allHoles,moduleOfCol,moduleOfRailIndex,moduleSeamXs,boardRowZs,spansSeam,spansBoardRows,dipHoles,rotateOffsetDelta,footprintHoles,componentPinHoles,remapLayout,offboardTerminalPosition,offboardBodyPosition,OFFBOARD_BODY_HEIGHT,offboardBodyRect}})();
const $14=(()=>{
const {isBoardCount,isBoardRows,isBoardSizeId,RAILS}=$12;
const {componentPinHoles,netIdForHole,netIdForTerminal,parseHole,parseTerminalRef}=$13;
const {getEntry}=$1;
class UnionFind {
    parent = new Map();
    add(id) {
        if (!this.parent.has(id)) this.parent.set(id, id);
    }
    has(id) {
        return this.parent.has(id);
    }
    find(id) {
        const parent = this.parent;
        if (!parent.has(id)) return null;
        let root = id;
        for(;;){
            const p = parent.get(root);
            if (p === root) break;
            root = p;
        }
        let cur = id;
        while(cur !== root){
            const next = parent.get(cur);
            parent.set(cur, root);
            cur = next;
        }
        return root;
    }
    union(a, b) {
        this.add(a);
        this.add(b);
        const ra = this.find(a);
        const rb = this.find(b);
        if (ra === rb) return;
        if (ra < rb) this.parent.set(rb, ra);
        else this.parent.set(ra, rb);
    }
    roots() {
        const set = new Set();
        for (const id of this.parent.keys())set.add(this.find(id));
        return [
            ...set
        ].sort();
    }
}
function pinNetId(comp, entry, holes, pinName) {
    const idx = entry.pins.indexOf(pinName);
    if (idx < 0) return null;
    if (entry.placement === 'offboard') return netIdForTerminal(comp.id, pinName);
    if (!holes) return null;
    const h = holes[idx];
    return h ? netIdForHole(h) : null;
}
function buildNetlist(layout) {
    const uf = new UnionFind();
    const warnings = [];
    const board = {
        size: isBoardSizeId(layout?.board) ? layout.board : 'standard',
        count: isBoardCount(layout?.boardCount) ? layout.boardCount : 1,
        rows: isBoardRows(layout?.boardRows) ? layout.boardRows : 1
    };
    const components = Array.isArray(layout?.components) ? layout.components : [];
    const wires = Array.isArray(layout?.wires) ? layout.wires : [];
    const byId = new Map();
    for (const c of components){
        if (c && typeof c.id === 'string' && !byId.has(c.id)) byId.set(c.id, c);
    }
    for (const rail of RAILS)uf.add(netIdForHole({
        kind: 'rail',
        rail,
        index: 0
    }));
    const staticNetId = (ref)=>{
        if (typeof ref !== 'string') return null;
        const hole = parseHole(ref);
        if (hole) return netIdForHole(hole);
        const term = parseTerminalRef(ref);
        if (!term) return null;
        const comp = byId.get(term.componentId);
        if (!comp) return null;
        const entry = getEntry(comp.type);
        if (!entry || entry.placement !== 'offboard' || !entry.pins.includes(term.pin)) return null;
        return netIdForTerminal(term.componentId, term.pin);
    };
    for (const comp of components){
        if (!comp || typeof comp.type !== 'string') continue;
        const entry = getEntry(comp.type);
        if (!entry) continue;
        let holes = null;
        if (entry.placement === 'offboard') {
            for (const pin of entry.pins)uf.add(netIdForTerminal(comp.id, pin));
        } else {
            holes = componentPinHoles(comp, entry, board);
            if (!holes) continue;
            for (const h of holes)if (h) uf.add(netIdForHole(h));
        }
        if (entry.internalBridges) {
            for (const [pa, pb] of entry.internalBridges){
                const na = pinNetId(comp, entry, holes, pa);
                const nb = pinNetId(comp, entry, holes, pb);
                if (na && nb) uf.union(na, nb);
            }
        }
    }
    for (const wire of wires){
        if (!wire) continue;
        const a = staticNetId(wire.from);
        const b = staticNetId(wire.to);
        if (!a) warnings.push(`wire ${wire.id}: invalid endpoint "${String(wire.from)}"`);
        if (!b) warnings.push(`wire ${wire.id}: invalid endpoint "${String(wire.to)}"`);
        if (a && b) uf.union(a, b);
    }
    const nets = uf.roots();
    let ground = null;
    const ps = components.find((c)=>c && c.type === 'power_supply');
    if (ps) ground = uf.find(netIdForTerminal(ps.id, '-'));
    if (!ground) {
        const fg = components.find((c)=>c && c.type === 'function_generator');
        if (fg) ground = uf.find(netIdForTerminal(fg.id, 'gnd'));
    }
    if (!ground) {
        ground = nets.length > 0 ? nets[0] : null;
        warnings.push('no ground');
    }
    return {
        netOf: (ref)=>{
            const id = staticNetId(ref);
            return id ? uf.find(id) : null;
        },
        nets,
        ground,
        warnings
    };
}

return {buildNetlist}})();
const $15=(()=>{
const GMIN = 1e-9;
const NR_MAX_ITERS = 40;
const NR_TOL = 1e-6;
const PN_MAX_STEP = 0.5;
function pnLimit(vNew, vOld, maxStep = PN_MAX_STEP) {
    const dv = vNew - vOld;
    if (dv > maxStep) return vOld + maxStep;
    if (dv < -maxStep) return vOld - maxStep;
    return vNew;
}
const SINGULAR_EPS = 1e-13;
class MnaSystem {
    nodeCount;
    scratch;
    a;
    b;
    lu;
    luSrc;
    perm;
    hasFactor = false;
    constructor(nodeCount){
        const n = Math.max(0, nodeCount | 0);
        this.nodeCount = n;
        this.a = new Float64Array(n * n);
        this.b = new Float64Array(n);
        this.lu = new Float64Array(n * n);
        this.luSrc = new Float64Array(n * n);
        this.perm = new Int32Array(n);
        this.scratch = new Float64Array(n);
    }
    beginStamp() {
        const n = this.nodeCount;
        this.a.fill(0);
        this.b.fill(0);
        for(let i = 0; i < n; i++)this.a[i * n + i] = GMIN;
    }
    addElement(row, col, value) {
        if (row >= 0 && col >= 0) this.a[row * this.nodeCount + col] += value;
    }
    addConductance(a, b, g) {
        const n = this.nodeCount;
        if (a >= 0) this.a[a * n + a] += g;
        if (b >= 0) this.a[b * n + b] += g;
        if (a >= 0 && b >= 0) {
            this.a[a * n + b] -= g;
            this.a[b * n + a] -= g;
        }
    }
    addCurrent(node, current) {
        if (node >= 0) this.b[node] += current;
    }
    addNorton(plus, minus, v, rout) {
        const r = rout > 1e-6 ? rout : 1e-6;
        const g = 1 / r;
        this.addConductance(plus, minus, g);
        this.addCurrent(plus, v * g);
        this.addCurrent(minus, -v * g);
    }
    factorIfNeeded() {
        const n = this.nodeCount;
        if (n === 0) return true;
        const a = this.a;
        const luSrc = this.luSrc;
        if (this.hasFactor) {
            let same = true;
            for(let i = 0; i < a.length; i++){
                if (a[i] !== luSrc[i]) {
                    same = false;
                    break;
                }
            }
            if (same) return true;
        }
        luSrc.set(a);
        const lu = this.lu;
        lu.set(a);
        const perm = this.perm;
        for(let k = 0; k < n; k++){
            let p = k;
            let max = Math.abs(lu[k * n + k]);
            for(let i = k + 1; i < n; i++){
                const v = Math.abs(lu[i * n + k]);
                if (v > max) {
                    max = v;
                    p = i;
                }
            }
            if (!(max > SINGULAR_EPS)) {
                this.hasFactor = false;
                return false;
            }
            perm[k] = p;
            if (p !== k) {
                for(let j = 0; j < n; j++){
                    const t = lu[k * n + j];
                    lu[k * n + j] = lu[p * n + j];
                    lu[p * n + j] = t;
                }
            }
            const pivInv = 1 / lu[k * n + k];
            for(let i = k + 1; i < n; i++){
                const m = lu[i * n + k] * pivInv;
                lu[i * n + k] = m;
                if (m !== 0) {
                    for(let j = k + 1; j < n; j++)lu[i * n + j] -= m * lu[k * n + j];
                }
            }
        }
        this.hasFactor = true;
        return true;
    }
    solveInto(x) {
        const n = this.nodeCount;
        if (n === 0) return;
        if (!this.hasFactor) return;
        const lu = this.lu;
        const perm = this.perm;
        x.set(this.b);
        for(let k = 0; k < n; k++){
            const p = perm[k];
            if (p !== k) {
                const t = x[k];
                x[k] = x[p];
                x[p] = t;
            }
        }
        for(let i = 1; i < n; i++){
            let s = x[i];
            const row = i * n;
            for(let j = 0; j < i; j++)s -= lu[row + j] * x[j];
            x[i] = s;
        }
        for(let i = n - 1; i >= 0; i--){
            let s = x[i];
            const row = i * n;
            for(let j = i + 1; j < n; j++)s -= lu[row + j] * x[j];
            x[i] = s / lu[row + i];
        }
    }
}
function solveNewton(sys, stampAll, x, maxIter = NR_MAX_ITERS, tol = NR_TOL) {
    const n = sys.nodeCount;
    if (n === 0) return {
        converged: true,
        iterations: 0,
        singular: false
    };
    const xNext = sys.scratch;
    for(let iter = 1; iter <= maxIter; iter++){
        sys.beginStamp();
        stampAll(x);
        if (!sys.factorIfNeeded()) {
            return {
                converged: false,
                iterations: iter,
                singular: true
            };
        }
        sys.solveInto(xNext);
        let maxDelta = 0;
        for(let i = 0; i < n; i++){
            const d = Math.abs(xNext[i] - x[i]);
            if (d > maxDelta) maxDelta = d;
        }
        x.set(xNext);
        if (maxDelta < tol) return {
            converged: true,
            iterations: iter,
            singular: false
        };
        if (!Number.isFinite(maxDelta)) return {
            converged: false,
            iterations: iter,
            singular: false
        };
    }
    return {
        converged: false,
        iterations: maxIter,
        singular: false
    };
}

return {GMIN,NR_MAX_ITERS,NR_TOL,PN_MAX_STEP,pnLimit,MnaSystem,solveNewton}})();
const $16=(()=>{
const {paramOf}=$1;
const {pnLimit}=$15;
const VT = 0.025852;
const G_ON = 20;
const G_OFF = 1e-9;
const LED_VF = {
    red: 1.8,
    green: 2.2,
    yellow: 2.0,
    blue: 3.0,
    white: 3.2
};
const LED_FULL_CURRENT = 0.01;
const LED_BURN_CURRENT = 0.03;
const LED_BURN_TIME = 1e-3;
const EXP_CAP = 80;
const EXP_CAP_E = Math.exp(EXP_CAP);
function expSafe(u) {
    return u <= EXP_CAP ? Math.exp(u) : EXP_CAP_E * (1 + (u - EXP_CAP));
}
function expSafeDeriv(u) {
    return u <= EXP_CAP ? Math.exp(u) : EXP_CAP_E;
}
function vAt(x, node) {
    return node >= 0 ? x[node] : 0;
}
function clampResistance(r) {
    if (!Number.isFinite(r)) return 1000;
    return Math.min(Math.max(r, 1e-3), 1e12);
}
function asNumber(v, fallback) {
    if (typeof v === 'number') return Number.isFinite(v) ? v : fallback;
    if (typeof v === 'string') {
        const n = parseFloat(v);
        return Number.isFinite(n) ? n : fallback;
    }
    if (typeof v === 'boolean') return v ? 1 : 0;
    return fallback;
}
function asString(v, fallback) {
    return typeof v === 'string' ? v : fallback;
}
function asBool(v, fallback) {
    if (typeof v === 'boolean') return v;
    if (typeof v === 'number') return v !== 0;
    if (typeof v === 'string') return v === 'true' || v === '1' || v === 'on';
    return fallback;
}
class BaseDevice {
    comp;
    entry;
    nodes;
    nonlinear = false;
    constructor(comp, entry, nodes){
        this.comp = comp;
        this.entry = entry;
        this.nodes = nodes;
    }
    num(key, fallback) {
        return asNumber(paramOf(this.comp.params, this.entry, key), fallback);
    }
    str(key, fallback) {
        return asString(paramOf(this.comp.params, this.entry, key), fallback);
    }
    bool(key, fallback) {
        return asBool(paramOf(this.comp.params, this.entry, key), fallback);
    }
    beginStep(_time, _dt) {}
    endStep(_x) {}
    setRuntimeParam(_key, _value) {}
    fillTelemetry(_t) {}
}
class ResistorDevice extends BaseDevice {
    g;
    i = 0;
    v = 0;
    constructor(comp, entry, nodes){
        super(comp, entry, nodes);
        this.g = 1 / clampResistance(this.num('resistance', 1000));
    }
    stamp(ctx) {
        ctx.addConductance(this.nodes[0], this.nodes[1], this.g);
    }
    endStep(x) {
        this.v = vAt(x, this.nodes[0]) - vAt(x, this.nodes[1]);
        this.i = this.v * this.g;
    }
    setRuntimeParam(key, value) {
        if (key === 'resistance') this.g = 1 / clampResistance(asNumber(value, 1 / this.g));
    }
    fillTelemetry(t) {
        t.current = this.i;
        t.power = this.i * this.v;
    }
}
class CapacitorDevice extends BaseDevice {
    c;
    vPrev = 0;
    geq = 0;
    ieq = 0;
    i = 0;
    constructor(comp, entry, nodes){
        super(comp, entry, nodes);
        this.c = Math.max(this.num('capacitance', 1e-5), 1e-15);
    }
    beginStep(_time, dt) {
        this.geq = this.c / dt;
        this.ieq = this.geq * this.vPrev;
    }
    stamp(ctx) {
        const a = this.nodes[0];
        const b = this.nodes[1];
        ctx.addConductance(a, b, this.geq);
        ctx.addCurrent(a, this.ieq);
        ctx.addCurrent(b, -this.ieq);
    }
    endStep(x) {
        const v = vAt(x, this.nodes[0]) - vAt(x, this.nodes[1]);
        this.i = this.geq * (v - this.vPrev);
        this.vPrev = v;
    }
    setRuntimeParam(key, value) {
        if (key === 'capacitance') this.c = Math.max(asNumber(value, this.c), 1e-15);
    }
    fillTelemetry(t) {
        t.current = this.i;
    }
}
class InductorDevice extends BaseDevice {
    l;
    iPrev = 0;
    geq = 0;
    constructor(comp, entry, nodes){
        super(comp, entry, nodes);
        this.l = Math.max(this.num('inductance', 0.01), 1e-12);
    }
    beginStep(_time, dt) {
        this.geq = dt / this.l;
    }
    stamp(ctx) {
        const a = this.nodes[0];
        const b = this.nodes[1];
        ctx.addConductance(a, b, this.geq);
        ctx.addCurrent(a, -this.iPrev);
        ctx.addCurrent(b, this.iPrev);
    }
    endStep(x) {
        const v = vAt(x, this.nodes[0]) - vAt(x, this.nodes[1]);
        this.iPrev += this.geq * v;
    }
    setRuntimeParam(key, value) {
        if (key === 'inductance') this.l = Math.max(asNumber(value, this.l), 1e-12);
    }
    fillTelemetry(t) {
        t.current = this.iPrev;
    }
}
class PotentiometerDevice extends BaseDevice {
    rTotal;
    pos;
    constructor(comp, entry, nodes){
        super(comp, entry, nodes);
        this.rTotal = clampResistance(this.num('resistance', 10000));
        this.pos = Math.min(Math.max(this.num('position', 0.5), 0), 1);
    }
    stamp(ctx) {
        const r1 = Math.max(this.rTotal * this.pos, 0.5);
        const r2 = Math.max(this.rTotal * (1 - this.pos), 0.5);
        ctx.addConductance(this.nodes[0], this.nodes[1], 1 / r1);
        ctx.addConductance(this.nodes[1], this.nodes[2], 1 / r2);
    }
    setRuntimeParam(key, value) {
        if (key === 'position') this.pos = Math.min(Math.max(asNumber(value, this.pos), 0), 1);
        else if (key === 'resistance') this.rTotal = clampResistance(asNumber(value, this.rTotal));
    }
}
class PhotoresistorDevice extends BaseDevice {
    g;
    i = 0;
    constructor(comp, entry, nodes){
        super(comp, entry, nodes);
        this.g = 0;
        this.setLight(this.num('light', 0.5));
    }
    setLight(light) {
        const l = Math.min(Math.max(light, 0), 1);
        this.g = 1 / (200 * Math.pow(10, 3 * (1 - l)));
    }
    stamp(ctx) {
        ctx.addConductance(this.nodes[0], this.nodes[1], this.g);
    }
    endStep(x) {
        this.i = (vAt(x, this.nodes[0]) - vAt(x, this.nodes[1])) * this.g;
    }
    setRuntimeParam(key, value) {
        if (key === 'light') this.setLight(asNumber(value, 0.5));
    }
    fillTelemetry(t) {
        t.current = this.i;
    }
}
class DiodeDevice extends BaseDevice {
    nonlinear = true;
    isat = 1e-12;
    nVt = 1.2 * VT;
    vLast = 0;
    i = 0;
    v = 0;
    stamp(ctx, x) {
        const a = this.nodes[0];
        const c = this.nodes[1];
        const vd = pnLimit(vAt(x, a) - vAt(x, c), this.vLast);
        this.vLast = vd;
        const u = vd / this.nVt;
        const id = this.isat * (expSafe(u) - 1);
        const gd = this.isat * expSafeDeriv(u) / this.nVt + 1e-12;
        ctx.addConductance(a, c, gd);
        const ieq = id - gd * vd;
        ctx.addCurrent(a, -ieq);
        ctx.addCurrent(c, ieq);
    }
    endStep(x) {
        this.v = vAt(x, this.nodes[0]) - vAt(x, this.nodes[1]);
        this.i = this.isat * (expSafe(this.v / this.nVt) - 1);
    }
    fillTelemetry(t) {
        t.current = this.i;
        t.power = this.i * this.v;
    }
}
class LedDevice extends DiodeDevice {
    burned = false;
    burnCurrentMa = 0;
    brightness = 0;
    overTime = 0;
    dtLast = 0;
    constructor(comp, entry, nodes){
        super(comp, entry, nodes);
        const color = this.str('color', 'red');
        const vf = LED_VF[color] ?? LED_VF.red;
        this.nVt = 2 * VT;
        this.isat = LED_FULL_CURRENT / (expSafe(vf / this.nVt) - 1);
    }
    beginStep(_time, dt) {
        this.dtLast = dt;
    }
    endStep(x) {
        super.endStep(x);
        if (!this.burned) {
            if (this.i > LED_BURN_CURRENT) {
                this.overTime += this.dtLast;
                if (this.overTime > LED_BURN_TIME) {
                    this.burned = true;
                    this.burnCurrentMa = this.i * 1000;
                }
            } else {
                this.overTime = 0;
            }
        }
        this.brightness = this.burned ? 0 : Math.min(Math.max(this.i / LED_FULL_CURRENT, 0), 1);
    }
    fillTelemetry(t) {
        super.fillTelemetry(t);
        t.ledBrightness = this.brightness;
        t.burned = this.burned;
    }
}
class BjtDevice extends BaseDevice {
    nonlinear = true;
    static IS = 1e-14;
    static BF = 150;
    static BR = 3;
    sgn;
    vbeLast = 0;
    vbcLast = 0;
    iC = 0;
    constructor(comp, entry, nodes, pnp){
        super(comp, entry, nodes);
        this.sgn = pnp ? -1 : 1;
    }
    stamp(ctx, x) {
        const nE = this.nodes[0];
        const nB = this.nodes[1];
        const nC = this.nodes[2];
        const s = this.sgn;
        const vE = vAt(x, nE);
        const vB = vAt(x, nB);
        const vC = vAt(x, nC);
        const u1 = pnLimit(s * (vB - vE), this.vbeLast);
        const u2 = pnLimit(s * (vB - vC), this.vbcLast);
        this.vbeLast = u1;
        this.vbcLast = u2;
        const IS = BjtDevice.IS;
        const BF = BjtDevice.BF;
        const BR = BjtDevice.BR;
        const e1 = u1 / VT;
        const e2 = u2 / VT;
        const f1 = IS * (expSafe(e1) - 1);
        const f2 = IS * (expSafe(e2) - 1);
        const g1 = IS * expSafeDeriv(e1) / VT + 1e-12;
        const g2 = IS * expSafeDeriv(e2) / VT + 1e-12;
        const kr = 1 + 1 / BR;
        const IC0 = f1 - f2 * kr;
        const IB0 = f1 / BF + f2 / BR;
        const dIC1 = g1;
        const dIC2 = -g2 * kr;
        const dIB1 = g1 / BF;
        const dIB2 = g2 / BR;
        ctx.addElement(nC, nB, dIC1 + dIC2);
        ctx.addElement(nC, nE, -dIC1);
        ctx.addElement(nC, nC, -dIC2);
        const cC = s * (IC0 - dIC1 * u1 - dIC2 * u2);
        ctx.addCurrent(nC, -cC);
        ctx.addElement(nB, nB, dIB1 + dIB2);
        ctx.addElement(nB, nE, -dIB1);
        ctx.addElement(nB, nC, -dIB2);
        const cB = s * (IB0 - dIB1 * u1 - dIB2 * u2);
        ctx.addCurrent(nB, -cB);
        ctx.addElement(nE, nB, -(dIC1 + dIC2 + dIB1 + dIB2));
        ctx.addElement(nE, nE, dIC1 + dIB1);
        ctx.addElement(nE, nC, dIC2 + dIB2);
        ctx.addCurrent(nE, cC + cB);
    }
    endStep(x) {
        const s = this.sgn;
        const vE = vAt(x, this.nodes[0]);
        const vB = vAt(x, this.nodes[1]);
        const vC = vAt(x, this.nodes[2]);
        const f1 = BjtDevice.IS * (expSafe(s * (vB - vE) / VT) - 1);
        const f2 = BjtDevice.IS * (expSafe(s * (vB - vC) / VT) - 1);
        this.iC = s * (f1 - f2 * (1 + 1 / BjtDevice.BR));
    }
    fillTelemetry(t) {
        t.current = this.iC;
    }
}
class NmosDevice extends BaseDevice {
    nonlinear = true;
    static K = 0.1;
    static VTH = 2;
    static LAMBDA = 0.01;
    vgsLast = 0;
    vdsLast = 0;
    iD = 0;
    static current(vgs, vds) {
        const reverse = vds < 0;
        const fVgs = reverse ? vgs - vds : vgs;
        const fVds = reverse ? -vds : vds;
        const vov = fVgs - NmosDevice.VTH;
        let id = 0;
        if (vov > 0) {
            const cl = 1 + NmosDevice.LAMBDA * fVds;
            id = fVds < vov ? NmosDevice.K * (vov - 0.5 * fVds) * fVds * cl : 0.5 * NmosDevice.K * vov * vov * cl;
        }
        return reverse ? -id : id;
    }
    stamp(ctx, x) {
        const nS = this.nodes[0];
        const nG = this.nodes[1];
        const nD = this.nodes[2];
        const vgs = pnLimit(vAt(x, nG) - vAt(x, nS), this.vgsLast, 1.0);
        const vds = pnLimit(vAt(x, nD) - vAt(x, nS), this.vdsLast, 1.0);
        this.vgsLast = vgs;
        this.vdsLast = vds;
        const reverse = vds < 0;
        const fVgs = reverse ? vgs - vds : vgs;
        const fVds = reverse ? -vds : vds;
        const K = NmosDevice.K;
        const lambda = NmosDevice.LAMBDA;
        const vov = fVgs - NmosDevice.VTH;
        let fId = 0;
        let fGm = 0;
        let fGds = 0;
        if (vov > 0) {
            const cl = 1 + lambda * fVds;
            if (fVds < vov) {
                fId = K * (vov - 0.5 * fVds) * fVds * cl;
                fGm = K * fVds * cl;
                fGds = K * (vov - fVds) * cl + K * (vov - 0.5 * fVds) * fVds * lambda;
            } else {
                fId = 0.5 * K * vov * vov * cl;
                fGm = K * vov * cl;
                fGds = 0.5 * K * vov * vov * lambda;
            }
        }
        const id = reverse ? -fId : fId;
        const dIdVgs = reverse ? -fGm : fGm;
        const dIdVds = (reverse ? fGm + fGds : fGds) + 1e-9;
        ctx.addElement(nD, nG, dIdVgs);
        ctx.addElement(nD, nD, dIdVds);
        ctx.addElement(nD, nS, -(dIdVgs + dIdVds));
        const c = id - dIdVgs * vgs - dIdVds * vds;
        ctx.addCurrent(nD, -c);
        ctx.addElement(nS, nG, -dIdVgs);
        ctx.addElement(nS, nD, -dIdVds);
        ctx.addElement(nS, nS, dIdVgs + dIdVds);
        ctx.addCurrent(nS, c);
    }
    endStep(x) {
        const vs = vAt(x, this.nodes[0]);
        const vg = vAt(x, this.nodes[1]);
        const vd = vAt(x, this.nodes[2]);
        this.iD = NmosDevice.current(vg - vs, vd - vs);
    }
    fillTelemetry(t) {
        t.current = this.iD;
    }
}
class PushbuttonDevice extends BaseDevice {
    pressed;
    constructor(comp, entry, nodes){
        super(comp, entry, nodes);
        this.pressed = this.bool('pressed', false);
    }
    stamp(ctx) {
        ctx.addConductance(this.nodes[0], this.nodes[2], this.pressed ? G_ON : G_OFF);
    }
    setRuntimeParam(key, value) {
        if (key === 'pressed') this.pressed = asBool(value, this.pressed);
    }
    fillTelemetry(t) {
        t.pressed = this.pressed;
    }
}
class SlideSwitchDevice extends BaseDevice {
    state;
    constructor(comp, entry, nodes){
        super(comp, entry, nodes);
        this.state = this.str('state', 'a');
    }
    stamp(ctx) {
        ctx.addConductance(this.nodes[1], this.nodes[0], this.state === 'a' ? G_ON : G_OFF);
        ctx.addConductance(this.nodes[1], this.nodes[2], this.state === 'b' ? G_ON : G_OFF);
    }
    setRuntimeParam(key, value) {
        if (key === 'state') this.state = asString(value, this.state);
    }
}
class DipSwitch8Device extends BaseDevice {
    on;
    constructor(comp, entry, nodes){
        super(comp, entry, nodes);
        this.on = this.str('on', '00000000');
    }
    stamp(ctx) {
        for(let i = 0; i < 8; i++){
            const closed = this.on.charAt(i) === '1';
            ctx.addConductance(this.nodes[i], this.nodes[15 - i], closed ? G_ON : G_OFF);
        }
    }
    setRuntimeParam(key, value) {
        if (key === 'on') this.on = asString(value, this.on);
    }
}
const SEGMENT_NAMES = [
    'a',
    'b',
    'c',
    'd',
    'e',
    'f',
    'g',
    'dp'
];
const SEGMENT_LIT_CURRENT = 1e-3;
class SevenSegmentDevice extends BaseDevice {
    nonlinear = true;
    isat;
    nVt = 2 * VT;
    segNodes;
    comNode;
    vLast = new Float64Array(8);
    segI = new Float64Array(8);
    constructor(comp, entry, nodes){
        super(comp, entry, nodes);
        this.isat = LED_FULL_CURRENT / (expSafe(2.0 / this.nVt) - 1);
        this.segNodes = new Int32Array(8);
        for(let i = 0; i < SEGMENT_NAMES.length; i++){
            const seg = SEGMENT_NAMES[i];
            const pinName = seg === 'dp' ? 'DP' : seg.toUpperCase();
            const pinIdx = entry.pins.indexOf(pinName);
            this.segNodes[i] = pinIdx >= 0 && pinIdx < nodes.length ? nodes[pinIdx] : -1;
        }
        const comIdx = entry.pins.indexOf('COM1');
        this.comNode = comIdx >= 0 && comIdx < nodes.length ? nodes[comIdx] : -1;
    }
    stamp(ctx, x) {
        const com = this.comNode;
        const vCom = vAt(x, com);
        for(let i = 0; i < 8; i++){
            const a = this.segNodes[i];
            const vd = pnLimit(vAt(x, a) - vCom, this.vLast[i]);
            this.vLast[i] = vd;
            const u = vd / this.nVt;
            const id = this.isat * (expSafe(u) - 1);
            const gd = this.isat * expSafeDeriv(u) / this.nVt + 1e-12;
            ctx.addConductance(a, com, gd);
            const ieq = id - gd * vd;
            ctx.addCurrent(a, -ieq);
            ctx.addCurrent(com, ieq);
        }
    }
    endStep(x) {
        const vCom = vAt(x, this.comNode);
        for(let i = 0; i < 8; i++){
            const vd = vAt(x, this.segNodes[i]) - vCom;
            this.segI[i] = this.isat * (expSafe(vd / this.nVt) - 1);
        }
    }
    fillTelemetry(t) {
        const segments = {};
        for(let i = 0; i < SEGMENT_NAMES.length; i++){
            segments[SEGMENT_NAMES[i]] = this.segI[i] > SEGMENT_LIT_CURRENT;
        }
        t.segments = segments;
    }
}
class BuzzerDevice extends BaseDevice {
    static R = 300;
    sounding = false;
    i = 0;
    stamp(ctx) {
        ctx.addConductance(this.nodes[0], this.nodes[1], 1 / BuzzerDevice.R);
    }
    endStep(x) {
        const v = vAt(x, this.nodes[0]) - vAt(x, this.nodes[1]);
        this.i = v / BuzzerDevice.R;
        this.sounding = Math.abs(v) > 1;
    }
    fillTelemetry(t) {
        t.current = this.i;
        t.sounding = this.sounding;
    }
}
class PowerSupplyDevice extends BaseDevice {
    static ROUT = 0.01;
    voltage;
    current = 0;
    constructor(comp, entry, nodes){
        super(comp, entry, nodes);
        this.voltage = this.num('voltage', 5);
    }
    stamp(ctx) {
        ctx.addNorton(this.nodes[0], this.nodes[1], this.voltage, PowerSupplyDevice.ROUT);
    }
    endStep(x) {
        const v = vAt(x, this.nodes[0]) - vAt(x, this.nodes[1]);
        this.current = (this.voltage - v) / PowerSupplyDevice.ROUT;
    }
    setRuntimeParam(key, value) {
        if (key === 'voltage') this.voltage = asNumber(value, this.voltage);
    }
    fillTelemetry(t) {
        t.current = this.current;
        const v = this.voltage - this.current * PowerSupplyDevice.ROUT;
        t.power = this.current * v;
    }
}
class FunctionGeneratorDevice extends BaseDevice {
    static ROUT = 50;
    waveform;
    frequency;
    amplitude;
    offset;
    vNow;
    i = 0;
    constructor(comp, entry, nodes){
        super(comp, entry, nodes);
        this.waveform = this.str('waveform', 'square');
        this.frequency = Math.max(this.num('frequency', 1), 0);
        this.amplitude = this.num('amplitude', 2.5);
        this.offset = this.num('offset', 2.5);
        this.vNow = this.offset;
    }
    beginStep(time, dt) {
        const t = time + dt;
        const phase = this.frequency * t;
        const p = phase - Math.floor(phase);
        let w;
        switch(this.waveform){
            case 'sine':
                w = Math.sin(2 * Math.PI * p);
                break;
            case 'triangle':
                w = p < 0.25 ? 4 * p : p < 0.75 ? 2 - 4 * p : 4 * p - 4;
                break;
            case 'square':
            default:
                w = p < 0.5 ? 1 : -1;
                break;
        }
        this.vNow = this.offset + this.amplitude * w;
    }
    stamp(ctx) {
        ctx.addNorton(this.nodes[0], this.nodes[1], this.vNow, FunctionGeneratorDevice.ROUT);
    }
    endStep(x) {
        const v = vAt(x, this.nodes[0]) - vAt(x, this.nodes[1]);
        this.i = (this.vNow - v) / FunctionGeneratorDevice.ROUT;
    }
    setRuntimeParam(key, value) {
        switch(key){
            case 'waveform':
                this.waveform = asString(value, this.waveform);
                break;
            case 'frequency':
                this.frequency = Math.max(asNumber(value, this.frequency), 0);
                break;
            case 'amplitude':
                this.amplitude = asNumber(value, this.amplitude);
                break;
            case 'offset':
                this.offset = asNumber(value, this.offset);
                break;
        }
    }
    fillTelemetry(t) {
        t.current = this.i;
    }
}
function createDevice(model, comp, entry, nodes) {
    switch(model){
        case 'resistor':
            return new ResistorDevice(comp, entry, nodes);
        case 'capacitor':
            return new CapacitorDevice(comp, entry, nodes);
        case 'inductor':
            return new InductorDevice(comp, entry, nodes);
        case 'potentiometer':
            return new PotentiometerDevice(comp, entry, nodes);
        case 'photoresistor':
            return new PhotoresistorDevice(comp, entry, nodes);
        case 'diode':
            return new DiodeDevice(comp, entry, nodes);
        case 'led':
            return new LedDevice(comp, entry, nodes);
        case 'npn':
            return new BjtDevice(comp, entry, nodes, false);
        case 'pnp':
            return new BjtDevice(comp, entry, nodes, true);
        case 'nmos':
            return new NmosDevice(comp, entry, nodes);
        case 'pushbutton':
            return new PushbuttonDevice(comp, entry, nodes);
        case 'slide_switch':
            return new SlideSwitchDevice(comp, entry, nodes);
        case 'dip_switch_8':
            return new DipSwitch8Device(comp, entry, nodes);
        case 'seven_segment':
            return new SevenSegmentDevice(comp, entry, nodes);
        case 'buzzer':
            return new BuzzerDevice(comp, entry, nodes);
        case 'power_supply':
            return new PowerSupplyDevice(comp, entry, nodes);
        case 'function_generator':
            return new FunctionGeneratorDevice(comp, entry, nodes);
        default:
            return null;
    }
}

return {VT,G_ON,G_OFF,LED_VF,LED_FULL_CURRENT,LED_BURN_CURRENT,LED_BURN_TIME,LedDevice,PowerSupplyDevice,createDevice}})();
const $0=(()=>{
const {isBoardCount,isBoardSizeId}=$12;
const {componentPinHoles,formatHole}=$13;
const {getEntry}=$1;
const {createChip}=$5;
const {buildNetlist}=$14;
const {MnaSystem,solveNewton}=$15;
const {createDevice,LedDevice,PowerSupplyDevice}=$16;
const DEFAULT_DT = 5e-5;
const NO_NET = -2;
const MSG_NO_POWER = 'no power supply';
const MSG_SINGULAR = 'circuit matrix is singular — check connections';
const MSG_NO_CONVERGE = 'solver failed to converge — results may be inaccurate';
const MSG_NUMERIC = 'numerical error in solver — voltages were reset';
class ChipRuntime {
    comp;
    entry;
    chip;
    pinIndex = new Map();
    pinNodes;
    driveG;
    driveV;
    ctx;
    supplyPinIdx;
    supplyPinName;
    constructor(comp, entry, chip, nodes, x){
        this.comp = comp;
        this.entry = entry;
        this.chip = chip;
        const n = entry.pins.length;
        this.pinNodes = new Int32Array(n);
        for(let i = 0; i < n; i++){
            this.pinNodes[i] = i < nodes.length ? nodes[i] : NO_NET;
            this.pinIndex.set(entry.pins[i], i);
        }
        this.driveG = new Float64Array(n);
        this.driveV = new Float64Array(n);
        const supply = entry.pins.findIndex((p)=>p === 'VCC' || p === 'VDD');
        this.supplyPinIdx = supply;
        this.supplyPinName = supply >= 0 ? entry.pins[supply] : '';
        this.ctx = new ChipCtx(this, x);
    }
}
class ChipCtx {
    rt;
    x;
    time = 0;
    dt = DEFAULT_DT;
    constructor(rt, x){
        this.rt = rt;
        this.x = x;
    }
    readPin(pin) {
        const i = this.rt.pinIndex.get(pin);
        if (i === undefined) return NaN;
        const node = this.rt.pinNodes[i];
        if (node <= NO_NET) return NaN;
        return node < 0 ? 0 : this.x[node];
    }
    drivePin(pin, drive) {
        const i = this.rt.pinIndex.get(pin);
        if (i === undefined) return;
        if (!drive) {
            this.rt.driveG[i] = 0;
            return;
        }
        const rout = drive.rout > 1e-3 ? drive.rout : 1e-3;
        this.rt.driveG[i] = 1 / rout;
        this.rt.driveV[i] = drive.v;
    }
}
class SimEngine {
    issues = [];
    time = 0;
    netlist;
    board;
    netIndex = new Map();
    sys;
    x;
    runtimes = [];
    devices = [];
    chips = [];
    deviceById = new Map();
    leds = [];
    supplies = [];
    ledReported;
    supplyWarned;
    isLinear;
    issueKeys = new Set();
    stampAllFn;
    firstSolveDone = false;
    constructor(layout){
        this.board = {
            size: isBoardSizeId(layout?.board) ? layout.board : 'standard',
            count: isBoardCount(layout?.boardCount) ? layout.boardCount : 1
        };
        this.netlist = buildNetlist(layout);
        for (const w of this.netlist.warnings)this.addIssue('warning', w);
        let n = 0;
        for (const net of this.netlist.nets){
            if (net !== this.netlist.ground) this.netIndex.set(net, n++);
        }
        this.sys = new MnaSystem(n);
        this.x = new Float64Array(n);
        this.stampAllFn = (xv)=>this.stampAll(xv);
        const components = Array.isArray(layout?.components) ? layout.components : [];
        let hasSupply = false;
        for (const comp of components){
            const rt = {
                comp,
                entry: null,
                pinNodes: null,
                device: null,
                chip: null
            };
            this.runtimes.push(rt);
            try {
                if (!comp || typeof comp.id !== 'string' || typeof comp.type !== 'string') {
                    this.addIssue('error', 'component with missing id/type — excluded from simulation');
                    continue;
                }
                const entry = getEntry(comp.type);
                if (!entry) {
                    this.addIssue('error', `component ${comp.id} has unknown type "${comp.type}" — excluded from simulation`, comp.id);
                    continue;
                }
                rt.entry = entry;
                if (comp.type === 'power_supply') hasSupply = true;
                const nodes = this.resolvePinNodes(comp, entry);
                if (!nodes) {
                    this.addIssue('error', `component ${comp.id} is malformed (bad holes or anchor) — excluded from simulation`, comp.id);
                    continue;
                }
                rt.pinNodes = nodes;
                const sim = entry.sim;
                if (sim.kind === 'device') {
                    const device = createDevice(sim.model, comp, entry, nodes);
                    if (!device) {
                        this.addIssue('error', `component ${comp.id}: unknown device model "${sim.model}" — excluded from simulation`, comp.id);
                        continue;
                    }
                    rt.device = device;
                    this.devices.push(device);
                    this.deviceById.set(comp.id, device);
                    if (device instanceof LedDevice) this.leds.push(device);
                    if (device instanceof PowerSupplyDevice) this.supplies.push(device);
                } else if (sim.kind === 'chip') {
                    const chip = createChip(sim.model, comp);
                    if (!chip) {
                        this.addIssue('warning', `component ${comp.id}: chip model "${sim.model}" is not registered — excluded from simulation`, comp.id);
                        continue;
                    }
                    const crt = new ChipRuntime(comp, entry, chip, nodes, this.x);
                    rt.chip = crt;
                    this.chips.push(crt);
                }
            } catch (err) {
                this.addIssue('error', `component ${comp?.id ?? '?'} failed to initialize: ${String(err)}`, comp?.id);
            }
        }
        if (!hasSupply) this.addIssue('warning', MSG_NO_POWER);
        this.ledReported = new Uint8Array(this.leds.length);
        this.supplyWarned = new Uint8Array(this.supplies.length);
        let linear = true;
        for (const d of this.devices){
            if (d.nonlinear) {
                linear = false;
                break;
            }
        }
        this.isLinear = linear;
    }
    step(dt) {
        let h = dt ?? DEFAULT_DT;
        if (!(h > 0) || !Number.isFinite(h)) h = DEFAULT_DT;
        const t = this.time;
        const x = this.x;
        const chips = this.chips;
        for(let i = 0; i < chips.length; i++){
            const c = chips[i];
            c.ctx.time = t;
            c.ctx.dt = h;
            try {
                c.chip.step(c.ctx);
            } catch (err) {
                this.addIssue('error', `chip ${c.comp.id} model error: ${String(err)}`, c.comp.id);
            }
        }
        const devices = this.devices;
        for(let i = 0; i < devices.length; i++)devices[i].beginStep(t, h);
        if (this.sys.nodeCount > 0) {
            if (this.isLinear) {
                this.sys.beginStamp();
                this.stampAll(x);
                if (this.sys.factorIfNeeded()) this.sys.solveInto(x);
                else this.addIssue('warning', MSG_SINGULAR);
            } else {
                const res = solveNewton(this.sys, this.stampAllFn, x);
                if (res.singular) this.addIssue('warning', MSG_SINGULAR);
                else if (!res.converged) this.addIssue('warning', MSG_NO_CONVERGE);
            }
            for(let i = 0; i < x.length; i++){
                if (!Number.isFinite(x[i])) {
                    x.fill(0);
                    this.addIssue('warning', MSG_NUMERIC);
                    break;
                }
            }
        }
        for(let i = 0; i < devices.length; i++)devices[i].endStep(x);
        this.checkRuntimeIssues();
        if (!this.firstSolveDone) {
            this.firstSolveDone = true;
            this.checkChipSupplies();
        }
        this.time = t + h;
    }
    advance(seconds, dt) {
        if (!(seconds > 0) || !Number.isFinite(seconds)) return;
        let h = dt ?? DEFAULT_DT;
        if (!(h > 0) || !Number.isFinite(h)) h = DEFAULT_DT;
        const steps = Math.max(1, Math.round(seconds / h));
        for(let i = 0; i < steps; i++)this.step(h);
    }
    telemetry() {
        const netVoltages = {};
        const ground = this.netlist.ground;
        for (const net of this.netlist.nets){
            if (net === ground) {
                netVoltages[net] = 0;
            } else {
                const idx = this.netIndex.get(net);
                netVoltages[net] = idx === undefined ? NaN : this.x[idx];
            }
        }
        const components = {};
        for (const rt of this.runtimes){
            if (!rt.comp || typeof rt.comp.id !== 'string') continue;
            const tele = {
                pinVoltages: {}
            };
            if (rt.entry && rt.pinNodes) {
                const pins = rt.entry.pins;
                for(let i = 0; i < pins.length; i++){
                    tele.pinVoltages[pins[i]] = this.nodeVoltage(rt.pinNodes[i]);
                }
            }
            if (rt.device) {
                try {
                    rt.device.fillTelemetry(tele);
                } catch  {}
            }
            if (rt.chip && rt.chip.chip.outputs) {
                try {
                    const out = rt.chip.chip.outputs();
                    if (out) tele.outputs = out;
                } catch  {}
            }
            components[rt.comp.id] = tele;
        }
        return {
            time: this.time,
            netVoltages,
            components,
            issues: this.issues.slice()
        };
    }
    setRuntimeParam(componentId, key, value) {
        const device = this.deviceById.get(componentId);
        if (!device) return;
        try {
            device.setRuntimeParam(key, value);
        } catch  {}
    }
    netVoltage(ref) {
        const net = this.netlist.netOf(ref);
        if (!net) return NaN;
        if (net === this.netlist.ground) return 0;
        const idx = this.netIndex.get(net);
        return idx === undefined ? NaN : this.x[idx];
    }
    nodeVoltage(node) {
        if (node === -1) return 0;
        if (node < 0) return NaN;
        return this.x[node];
    }
    resolvePinNodes(comp, entry) {
        if (entry.placement === 'offboard') {
            const out = [];
            for (const pin of entry.pins){
                out.push(this.nodeOfNet(this.netlist.netOf(`${comp.id}:${pin}`)));
            }
            return out;
        }
        const holes = componentPinHoles(comp, entry, this.board);
        if (!holes) return null;
        const out = [];
        for (const h of holes){
            out.push(h ? this.nodeOfNet(this.netlist.netOf(formatHole(h))) : NO_NET);
        }
        return out;
    }
    nodeOfNet(net) {
        if (!net) return NO_NET;
        if (net === this.netlist.ground) return -1;
        const idx = this.netIndex.get(net);
        return idx === undefined ? NO_NET : idx;
    }
    stampAll(xv) {
        const sys = this.sys;
        const devices = this.devices;
        for(let i = 0; i < devices.length; i++)devices[i].stamp(sys, xv);
        const chips = this.chips;
        for(let i = 0; i < chips.length; i++){
            const c = chips[i];
            const pinNodes = c.pinNodes;
            const driveG = c.driveG;
            const driveV = c.driveV;
            for(let p = 0; p < pinNodes.length; p++){
                const g = driveG[p];
                if (g > 0) {
                    const node = pinNodes[p];
                    if (node >= 0) {
                        sys.addElement(node, node, g);
                        sys.addCurrent(node, driveV[p] * g);
                    }
                }
            }
        }
    }
    checkRuntimeIssues() {
        const leds = this.leds;
        for(let i = 0; i < leds.length; i++){
            if (this.ledReported[i] === 0 && leds[i].burned) {
                this.ledReported[i] = 1;
                const led = leds[i];
                this.addIssue('error', `LED ${led.comp.id} burned out (current ${Math.round(led.burnCurrentMa)}mA — add a series resistor)`, led.comp.id);
            }
        }
        const supplies = this.supplies;
        for(let i = 0; i < supplies.length; i++){
            if (this.supplyWarned[i] === 0 && Math.abs(supplies[i].current) > 2) {
                this.supplyWarned[i] = 1;
                this.addIssue('warning', `supply ${supplies[i].comp.id} current > 2A (possible short circuit)`, supplies[i].comp.id);
            }
        }
    }
    checkChipSupplies() {
        for (const c of this.chips){
            if (c.supplyPinIdx < 0) continue;
            const node = c.pinNodes[c.supplyPinIdx];
            const v = node === -1 ? 0 : node >= 0 ? this.x[node] : NaN;
            if (!(v >= 2)) {
                this.addIssue('warning', `chip ${c.comp.id} ${c.supplyPinName} pin not connected to a powered net`, c.comp.id);
            }
        }
    }
    addIssue(level, message, componentId) {
        if (this.issueKeys.has(message)) return;
        this.issueKeys.add(message);
        const issue = componentId ? {
            level,
            message,
            componentId
        } : {
            level,
            message
        };
        this.issues.push(issue);
    }
}

return {DEFAULT_DT,SimEngine}})();
const $19=(()=>{
const {BufferAttribute,BufferGeometry,Float32BufferAttribute,InstancedBufferAttribute,InterleavedBuffer,InterleavedBufferAttribute,TriangleFanDrawMode,TriangleStripDrawMode,TrianglesDrawMode,Vector3}=THREE;
function computeMikkTSpaceTangents( geometry, MikkTSpace, negateSign = true ) {
	if ( ! MikkTSpace || ! MikkTSpace.isReady ) {
		throw new Error( 'BufferGeometryUtils: Initialized MikkTSpace library required.' );
	}
	if ( ! geometry.hasAttribute( 'position' ) || ! geometry.hasAttribute( 'normal' ) || ! geometry.hasAttribute( 'uv' ) ) {
		throw new Error( 'BufferGeometryUtils: Tangents require "position", "normal", and "uv" attributes.' );
	}
	function getAttributeArray( attribute ) {
		if ( attribute.normalized || attribute.isInterleavedBufferAttribute ) {
			const dstArray = new Float32Array( attribute.count * attribute.itemSize );
			for ( let i = 0, j = 0; i < attribute.count; i ++ ) {
				dstArray[ j ++ ] = attribute.getX( i );
				dstArray[ j ++ ] = attribute.getY( i );
				if ( attribute.itemSize > 2 ) {
					dstArray[ j ++ ] = attribute.getZ( i );
				}
			}
			return dstArray;
		}
		if ( attribute.array instanceof Float32Array ) {
			return attribute.array;
		}
		return new Float32Array( attribute.array );
	}
	const _geometry = geometry.index ? geometry.toNonIndexed() : geometry;
	const tangents = MikkTSpace.generateTangents(
		getAttributeArray( _geometry.attributes.position ),
		getAttributeArray( _geometry.attributes.normal ),
		getAttributeArray( _geometry.attributes.uv )
	);
	if ( negateSign ) {
		for ( let i = 3; i < tangents.length; i += 4 ) {
			tangents[ i ] *= - 1;
		}
	}
	_geometry.setAttribute( 'tangent', new BufferAttribute( tangents, 4 ) );
	if ( geometry !== _geometry ) {
		geometry.copy( _geometry );
	}
	return geometry;
}
function mergeGeometries( geometries, useGroups = false ) {
	const isIndexed = geometries[ 0 ].index !== null;
	const attributesUsed = new Set( Object.keys( geometries[ 0 ].attributes ) );
	const morphAttributesUsed = new Set( Object.keys( geometries[ 0 ].morphAttributes ) );
	const attributes = {};
	const morphAttributes = {};
	const morphTargetsRelative = geometries[ 0 ].morphTargetsRelative;
	const mergedGeometry = new BufferGeometry();
	let offset = 0;
	for ( let i = 0; i < geometries.length; ++ i ) {
		const geometry = geometries[ i ];
		let attributesCount = 0;
		if ( isIndexed !== ( geometry.index !== null ) ) {
			console.error( 'THREE.BufferGeometryUtils: .mergeGeometries() failed with geometry at index ' + i + '. All geometries must have compatible attributes; make sure index attribute exists among all geometries, or in none of them.' );
			return null;
		}
		for ( const name in geometry.attributes ) {
			if ( ! attributesUsed.has( name ) ) {
				console.error( 'THREE.BufferGeometryUtils: .mergeGeometries() failed with geometry at index ' + i + '. All geometries must have compatible attributes; make sure "' + name + '" attribute exists among all geometries, or in none of them.' );
				return null;
			}
			if ( attributes[ name ] === undefined ) attributes[ name ] = [];
			attributes[ name ].push( geometry.attributes[ name ] );
			attributesCount ++;
		}
		if ( attributesCount !== attributesUsed.size ) {
			console.error( 'THREE.BufferGeometryUtils: .mergeGeometries() failed with geometry at index ' + i + '. Make sure all geometries have the same number of attributes.' );
			return null;
		}
		if ( morphTargetsRelative !== geometry.morphTargetsRelative ) {
			console.error( 'THREE.BufferGeometryUtils: .mergeGeometries() failed with geometry at index ' + i + '. .morphTargetsRelative must be consistent throughout all geometries.' );
			return null;
		}
		for ( const name in geometry.morphAttributes ) {
			if ( ! morphAttributesUsed.has( name ) ) {
				console.error( 'THREE.BufferGeometryUtils: .mergeGeometries() failed with geometry at index ' + i + '.  .morphAttributes must be consistent throughout all geometries.' );
				return null;
			}
			if ( morphAttributes[ name ] === undefined ) morphAttributes[ name ] = [];
			morphAttributes[ name ].push( geometry.morphAttributes[ name ] );
		}
		if ( useGroups ) {
			let count;
			if ( isIndexed ) {
				count = geometry.index.count;
			} else if ( geometry.attributes.position !== undefined ) {
				count = geometry.attributes.position.count;
			} else {
				console.error( 'THREE.BufferGeometryUtils: .mergeGeometries() failed with geometry at index ' + i + '. The geometry must have either an index or a position attribute' );
				return null;
			}
			mergedGeometry.addGroup( offset, count, i );
			offset += count;
		}
	}
	if ( isIndexed ) {
		let indexOffset = 0;
		const mergedIndex = [];
		for ( let i = 0; i < geometries.length; ++ i ) {
			const index = geometries[ i ].index;
			for ( let j = 0; j < index.count; ++ j ) {
				mergedIndex.push( index.getX( j ) + indexOffset );
			}
			indexOffset += geometries[ i ].attributes.position.count;
		}
		mergedGeometry.setIndex( mergedIndex );
	}
	for ( const name in attributes ) {
		const mergedAttribute = mergeAttributes( attributes[ name ] );
		if ( ! mergedAttribute ) {
			console.error( 'THREE.BufferGeometryUtils: .mergeGeometries() failed while trying to merge the ' + name + ' attribute.' );
			return null;
		}
		mergedGeometry.setAttribute( name, mergedAttribute );
	}
	for ( const name in morphAttributes ) {
		const numMorphTargets = morphAttributes[ name ][ 0 ].length;
		if ( numMorphTargets === 0 ) break;
		mergedGeometry.morphAttributes = mergedGeometry.morphAttributes || {};
		mergedGeometry.morphAttributes[ name ] = [];
		for ( let i = 0; i < numMorphTargets; ++ i ) {
			const morphAttributesToMerge = [];
			for ( let j = 0; j < morphAttributes[ name ].length; ++ j ) {
				morphAttributesToMerge.push( morphAttributes[ name ][ j ][ i ] );
			}
			const mergedMorphAttribute = mergeAttributes( morphAttributesToMerge );
			if ( ! mergedMorphAttribute ) {
				console.error( 'THREE.BufferGeometryUtils: .mergeGeometries() failed while trying to merge the ' + name + ' morphAttribute.' );
				return null;
			}
			mergedGeometry.morphAttributes[ name ].push( mergedMorphAttribute );
		}
	}
	return mergedGeometry;
}
function mergeAttributes( attributes ) {
	let TypedArray;
	let itemSize;
	let normalized;
	let gpuType = - 1;
	let arrayLength = 0;
	for ( let i = 0; i < attributes.length; ++ i ) {
		const attribute = attributes[ i ];
		if ( TypedArray === undefined ) TypedArray = attribute.array.constructor;
		if ( TypedArray !== attribute.array.constructor ) {
			console.error( 'THREE.BufferGeometryUtils: .mergeAttributes() failed. BufferAttribute.array must be of consistent array types across matching attributes.' );
			return null;
		}
		if ( itemSize === undefined ) itemSize = attribute.itemSize;
		if ( itemSize !== attribute.itemSize ) {
			console.error( 'THREE.BufferGeometryUtils: .mergeAttributes() failed. BufferAttribute.itemSize must be consistent across matching attributes.' );
			return null;
		}
		if ( normalized === undefined ) normalized = attribute.normalized;
		if ( normalized !== attribute.normalized ) {
			console.error( 'THREE.BufferGeometryUtils: .mergeAttributes() failed. BufferAttribute.normalized must be consistent across matching attributes.' );
			return null;
		}
		if ( gpuType === - 1 ) gpuType = attribute.gpuType;
		if ( gpuType !== attribute.gpuType ) {
			console.error( 'THREE.BufferGeometryUtils: .mergeAttributes() failed. BufferAttribute.gpuType must be consistent across matching attributes.' );
			return null;
		}
		arrayLength += attribute.count * itemSize;
	}
	const array = new TypedArray( arrayLength );
	const result = new BufferAttribute( array, itemSize, normalized );
	let offset = 0;
	for ( let i = 0; i < attributes.length; ++ i ) {
		const attribute = attributes[ i ];
		if ( attribute.isInterleavedBufferAttribute ) {
			const tupleOffset = offset / itemSize;
			for ( let j = 0, l = attribute.count; j < l; j ++ ) {
				for ( let c = 0; c < itemSize; c ++ ) {
					const value = attribute.getComponent( j, c );
					result.setComponent( j + tupleOffset, c, value );
				}
			}
		} else {
			array.set( attribute.array, offset );
		}
		offset += attribute.count * itemSize;
	}
	if ( gpuType !== undefined ) {
		result.gpuType = gpuType;
	}
	return result;
}
function deepCloneAttribute( attribute ) {
	if ( attribute.isInstancedInterleavedBufferAttribute || attribute.isInterleavedBufferAttribute ) {
		return deinterleaveAttribute( attribute );
	}
	if ( attribute.isInstancedBufferAttribute ) {
		return new InstancedBufferAttribute().copy( attribute );
	}
	return new BufferAttribute().copy( attribute );
}
function interleaveAttributes( attributes ) {
	let TypedArray;
	let arrayLength = 0;
	let stride = 0;
	for ( let i = 0, l = attributes.length; i < l; ++ i ) {
		const attribute = attributes[ i ];
		if ( TypedArray === undefined ) TypedArray = attribute.array.constructor;
		if ( TypedArray !== attribute.array.constructor ) {
			console.error( 'AttributeBuffers of different types cannot be interleaved' );
			return null;
		}
		arrayLength += attribute.array.length;
		stride += attribute.itemSize;
	}
	const interleavedBuffer = new InterleavedBuffer( new TypedArray( arrayLength ), stride );
	let offset = 0;
	const res = [];
	const getters = [ 'getX', 'getY', 'getZ', 'getW' ];
	const setters = [ 'setX', 'setY', 'setZ', 'setW' ];
	for ( let j = 0, l = attributes.length; j < l; j ++ ) {
		const attribute = attributes[ j ];
		const itemSize = attribute.itemSize;
		const count = attribute.count;
		const iba = new InterleavedBufferAttribute( interleavedBuffer, itemSize, offset, attribute.normalized );
		res.push( iba );
		offset += itemSize;
		for ( let c = 0; c < count; c ++ ) {
			for ( let k = 0; k < itemSize; k ++ ) {
				iba[ setters[ k ] ]( c, attribute[ getters[ k ] ]( c ) );
			}
		}
	}
	return res;
}
function deinterleaveAttribute( attribute ) {
	const cons = attribute.data.array.constructor;
	const count = attribute.count;
	const itemSize = attribute.itemSize;
	const normalized = attribute.normalized;
	const array = new cons( count * itemSize );
	let newAttribute;
	if ( attribute.isInstancedInterleavedBufferAttribute ) {
		newAttribute = new InstancedBufferAttribute( array, itemSize, normalized, attribute.meshPerAttribute );
	} else {
		newAttribute = new BufferAttribute( array, itemSize, normalized );
	}
	for ( let i = 0; i < count; i ++ ) {
		newAttribute.setX( i, attribute.getX( i ) );
		if ( itemSize >= 2 ) {
			newAttribute.setY( i, attribute.getY( i ) );
		}
		if ( itemSize >= 3 ) {
			newAttribute.setZ( i, attribute.getZ( i ) );
		}
		if ( itemSize >= 4 ) {
			newAttribute.setW( i, attribute.getW( i ) );
		}
	}
	return newAttribute;
}
function deinterleaveGeometry( geometry ) {
	const attributes = geometry.attributes;
	const morphTargets = geometry.morphTargets;
	const attrMap = new Map();
	for ( const key in attributes ) {
		const attr = attributes[ key ];
		if ( attr.isInterleavedBufferAttribute ) {
			if ( ! attrMap.has( attr ) ) {
				attrMap.set( attr, deinterleaveAttribute( attr ) );
			}
			attributes[ key ] = attrMap.get( attr );
		}
	}
	for ( const key in morphTargets ) {
		const attr = morphTargets[ key ];
		if ( attr.isInterleavedBufferAttribute ) {
			if ( ! attrMap.has( attr ) ) {
				attrMap.set( attr, deinterleaveAttribute( attr ) );
			}
			morphTargets[ key ] = attrMap.get( attr );
		}
	}
}
function estimateBytesUsed( geometry ) {
	let mem = 0;
	for ( const name in geometry.attributes ) {
		const attr = geometry.getAttribute( name );
		mem += attr.count * attr.itemSize * attr.array.BYTES_PER_ELEMENT;
	}
	const indices = geometry.getIndex();
	mem += indices ? indices.count * indices.itemSize * indices.array.BYTES_PER_ELEMENT : 0;
	return mem;
}
function mergeVertices( geometry, tolerance = 1e-4 ) {
	tolerance = Math.max( tolerance, Number.EPSILON );
	const hashToIndex = {};
	const indices = geometry.getIndex();
	const positions = geometry.getAttribute( 'position' );
	const vertexCount = indices ? indices.count : positions.count;
	let nextIndex = 0;
	const attributeNames = Object.keys( geometry.attributes );
	const tmpAttributes = {};
	const tmpMorphAttributes = {};
	const newIndices = [];
	const getters = [ 'getX', 'getY', 'getZ', 'getW' ];
	const setters = [ 'setX', 'setY', 'setZ', 'setW' ];
	for ( let i = 0, l = attributeNames.length; i < l; i ++ ) {
		const name = attributeNames[ i ];
		const attr = geometry.attributes[ name ];
		tmpAttributes[ name ] = new attr.constructor(
			new attr.array.constructor( attr.count * attr.itemSize ),
			attr.itemSize,
			attr.normalized
		);
		const morphAttributes = geometry.morphAttributes[ name ];
		if ( morphAttributes ) {
			if ( ! tmpMorphAttributes[ name ] ) tmpMorphAttributes[ name ] = [];
			morphAttributes.forEach( ( morphAttr, i ) => {
				const array = new morphAttr.array.constructor( morphAttr.count * morphAttr.itemSize );
				tmpMorphAttributes[ name ][ i ] = new morphAttr.constructor( array, morphAttr.itemSize, morphAttr.normalized );
			} );
		}
	}
	const halfTolerance = tolerance * 0.5;
	const exponent = Math.log10( 1 / tolerance );
	const hashMultiplier = Math.pow( 10, exponent );
	const hashAdditive = halfTolerance * hashMultiplier;
	for ( let i = 0; i < vertexCount; i ++ ) {
		const index = indices ? indices.getX( i ) : i;
		let hash = '';
		for ( let j = 0, l = attributeNames.length; j < l; j ++ ) {
			const name = attributeNames[ j ];
			const attribute = geometry.getAttribute( name );
			const itemSize = attribute.itemSize;
			for ( let k = 0; k < itemSize; k ++ ) {
				hash += `${ ~ ~ ( attribute[ getters[ k ] ]( index ) * hashMultiplier + hashAdditive ) },`;
			}
		}
		if ( hash in hashToIndex ) {
			newIndices.push( hashToIndex[ hash ] );
		} else {
			for ( let j = 0, l = attributeNames.length; j < l; j ++ ) {
				const name = attributeNames[ j ];
				const attribute = geometry.getAttribute( name );
				const morphAttributes = geometry.morphAttributes[ name ];
				const itemSize = attribute.itemSize;
				const newArray = tmpAttributes[ name ];
				const newMorphArrays = tmpMorphAttributes[ name ];
				for ( let k = 0; k < itemSize; k ++ ) {
					const getterFunc = getters[ k ];
					const setterFunc = setters[ k ];
					newArray[ setterFunc ]( nextIndex, attribute[ getterFunc ]( index ) );
					if ( morphAttributes ) {
						for ( let m = 0, ml = morphAttributes.length; m < ml; m ++ ) {
							newMorphArrays[ m ][ setterFunc ]( nextIndex, morphAttributes[ m ][ getterFunc ]( index ) );
						}
					}
				}
			}
			hashToIndex[ hash ] = nextIndex;
			newIndices.push( nextIndex );
			nextIndex ++;
		}
	}
	const result = geometry.clone();
	for ( const name in geometry.attributes ) {
		const tmpAttribute = tmpAttributes[ name ];
		result.setAttribute( name, new tmpAttribute.constructor(
			tmpAttribute.array.slice( 0, nextIndex * tmpAttribute.itemSize ),
			tmpAttribute.itemSize,
			tmpAttribute.normalized,
		) );
		if ( ! ( name in tmpMorphAttributes ) ) continue;
		for ( let j = 0; j < tmpMorphAttributes[ name ].length; j ++ ) {
			const tmpMorphAttribute = tmpMorphAttributes[ name ][ j ];
			result.morphAttributes[ name ][ j ] = new tmpMorphAttribute.constructor(
				tmpMorphAttribute.array.slice( 0, nextIndex * tmpMorphAttribute.itemSize ),
				tmpMorphAttribute.itemSize,
				tmpMorphAttribute.normalized,
			);
		}
	}
	result.setIndex( newIndices );
	return result;
}
function toTrianglesDrawMode( geometry, drawMode ) {
	if ( drawMode === TrianglesDrawMode ) {
		console.warn( 'THREE.BufferGeometryUtils.toTrianglesDrawMode(): Geometry already defined as triangles.' );
		return geometry;
	}
	if ( drawMode === TriangleFanDrawMode || drawMode === TriangleStripDrawMode ) {
		let index = geometry.getIndex();
		if ( index === null ) {
			const indices = [];
			const position = geometry.getAttribute( 'position' );
			if ( position !== undefined ) {
				for ( let i = 0; i < position.count; i ++ ) {
					indices.push( i );
				}
				geometry.setIndex( indices );
				index = geometry.getIndex();
			} else {
				console.error( 'THREE.BufferGeometryUtils.toTrianglesDrawMode(): Undefined position attribute. Processing not possible.' );
				return geometry;
			}
		}
		const numberOfTriangles = index.count - 2;
		const newIndices = [];
		if ( drawMode === TriangleFanDrawMode ) {
			for ( let i = 1; i <= numberOfTriangles; i ++ ) {
				newIndices.push( index.getX( 0 ) );
				newIndices.push( index.getX( i ) );
				newIndices.push( index.getX( i + 1 ) );
			}
		} else {
			for ( let i = 0; i < numberOfTriangles; i ++ ) {
				if ( i % 2 === 0 ) {
					newIndices.push( index.getX( i ) );
					newIndices.push( index.getX( i + 1 ) );
					newIndices.push( index.getX( i + 2 ) );
				} else {
					newIndices.push( index.getX( i + 2 ) );
					newIndices.push( index.getX( i + 1 ) );
					newIndices.push( index.getX( i ) );
				}
			}
		}
		if ( ( newIndices.length / 3 ) !== numberOfTriangles ) {
			console.error( 'THREE.BufferGeometryUtils.toTrianglesDrawMode(): Unable to generate correct amount of triangles.' );
		}
		const newGeometry = geometry.clone();
		newGeometry.setIndex( newIndices );
		newGeometry.clearGroups();
		return newGeometry;
	} else {
		console.error( 'THREE.BufferGeometryUtils.toTrianglesDrawMode(): Unknown draw mode:', drawMode );
		return geometry;
	}
}
function computeMorphedAttributes( object ) {
	const _vA = new Vector3();
	const _vB = new Vector3();
	const _vC = new Vector3();
	const _tempA = new Vector3();
	const _tempB = new Vector3();
	const _tempC = new Vector3();
	const _morphA = new Vector3();
	const _morphB = new Vector3();
	const _morphC = new Vector3();
	function _calculateMorphedAttributeData(
		object,
		attribute,
		morphAttribute,
		morphTargetsRelative,
		a,
		b,
		c,
		modifiedAttributeArray
	) {
		_vA.fromBufferAttribute( attribute, a );
		_vB.fromBufferAttribute( attribute, b );
		_vC.fromBufferAttribute( attribute, c );
		const morphInfluences = object.morphTargetInfluences;
		if ( morphAttribute && morphInfluences ) {
			_morphA.set( 0, 0, 0 );
			_morphB.set( 0, 0, 0 );
			_morphC.set( 0, 0, 0 );
			for ( let i = 0, il = morphAttribute.length; i < il; i ++ ) {
				const influence = morphInfluences[ i ];
				const morph = morphAttribute[ i ];
				if ( influence === 0 ) continue;
				_tempA.fromBufferAttribute( morph, a );
				_tempB.fromBufferAttribute( morph, b );
				_tempC.fromBufferAttribute( morph, c );
				if ( morphTargetsRelative ) {
					_morphA.addScaledVector( _tempA, influence );
					_morphB.addScaledVector( _tempB, influence );
					_morphC.addScaledVector( _tempC, influence );
				} else {
					_morphA.addScaledVector( _tempA.sub( _vA ), influence );
					_morphB.addScaledVector( _tempB.sub( _vB ), influence );
					_morphC.addScaledVector( _tempC.sub( _vC ), influence );
				}
			}
			_vA.add( _morphA );
			_vB.add( _morphB );
			_vC.add( _morphC );
		}
		if ( object.isSkinnedMesh ) {
			object.applyBoneTransform( a, _vA );
			object.applyBoneTransform( b, _vB );
			object.applyBoneTransform( c, _vC );
		}
		modifiedAttributeArray[ a * 3 + 0 ] = _vA.x;
		modifiedAttributeArray[ a * 3 + 1 ] = _vA.y;
		modifiedAttributeArray[ a * 3 + 2 ] = _vA.z;
		modifiedAttributeArray[ b * 3 + 0 ] = _vB.x;
		modifiedAttributeArray[ b * 3 + 1 ] = _vB.y;
		modifiedAttributeArray[ b * 3 + 2 ] = _vB.z;
		modifiedAttributeArray[ c * 3 + 0 ] = _vC.x;
		modifiedAttributeArray[ c * 3 + 1 ] = _vC.y;
		modifiedAttributeArray[ c * 3 + 2 ] = _vC.z;
	}
	const geometry = object.geometry;
	const material = object.material;
	let a, b, c;
	const index = geometry.index;
	const positionAttribute = geometry.attributes.position;
	const morphPosition = geometry.morphAttributes.position;
	const morphTargetsRelative = geometry.morphTargetsRelative;
	const normalAttribute = geometry.attributes.normal;
	const morphNormal = geometry.morphAttributes.position;
	const groups = geometry.groups;
	const drawRange = geometry.drawRange;
	let i, j, il, jl;
	let group;
	let start, end;
	const modifiedPosition = new Float32Array( positionAttribute.count * positionAttribute.itemSize );
	const modifiedNormal = new Float32Array( normalAttribute.count * normalAttribute.itemSize );
	if ( index !== null ) {
		if ( Array.isArray( material ) ) {
			for ( i = 0, il = groups.length; i < il; i ++ ) {
				group = groups[ i ];
				start = Math.max( group.start, drawRange.start );
				end = Math.min( ( group.start + group.count ), ( drawRange.start + drawRange.count ) );
				for ( j = start, jl = end; j < jl; j += 3 ) {
					a = index.getX( j );
					b = index.getX( j + 1 );
					c = index.getX( j + 2 );
					_calculateMorphedAttributeData(
						object,
						positionAttribute,
						morphPosition,
						morphTargetsRelative,
						a, b, c,
						modifiedPosition
					);
					_calculateMorphedAttributeData(
						object,
						normalAttribute,
						morphNormal,
						morphTargetsRelative,
						a, b, c,
						modifiedNormal
					);
				}
			}
		} else {
			start = Math.max( 0, drawRange.start );
			end = Math.min( index.count, ( drawRange.start + drawRange.count ) );
			for ( i = start, il = end; i < il; i += 3 ) {
				a = index.getX( i );
				b = index.getX( i + 1 );
				c = index.getX( i + 2 );
				_calculateMorphedAttributeData(
					object,
					positionAttribute,
					morphPosition,
					morphTargetsRelative,
					a, b, c,
					modifiedPosition
				);
				_calculateMorphedAttributeData(
					object,
					normalAttribute,
					morphNormal,
					morphTargetsRelative,
					a, b, c,
					modifiedNormal
				);
			}
		}
	} else {
		if ( Array.isArray( material ) ) {
			for ( i = 0, il = groups.length; i < il; i ++ ) {
				group = groups[ i ];
				start = Math.max( group.start, drawRange.start );
				end = Math.min( ( group.start + group.count ), ( drawRange.start + drawRange.count ) );
				for ( j = start, jl = end; j < jl; j += 3 ) {
					a = j;
					b = j + 1;
					c = j + 2;
					_calculateMorphedAttributeData(
						object,
						positionAttribute,
						morphPosition,
						morphTargetsRelative,
						a, b, c,
						modifiedPosition
					);
					_calculateMorphedAttributeData(
						object,
						normalAttribute,
						morphNormal,
						morphTargetsRelative,
						a, b, c,
						modifiedNormal
					);
				}
			}
		} else {
			start = Math.max( 0, drawRange.start );
			end = Math.min( positionAttribute.count, ( drawRange.start + drawRange.count ) );
			for ( i = start, il = end; i < il; i += 3 ) {
				a = i;
				b = i + 1;
				c = i + 2;
				_calculateMorphedAttributeData(
					object,
					positionAttribute,
					morphPosition,
					morphTargetsRelative,
					a, b, c,
					modifiedPosition
				);
				_calculateMorphedAttributeData(
					object,
					normalAttribute,
					morphNormal,
					morphTargetsRelative,
					a, b, c,
					modifiedNormal
				);
			}
		}
	}
	const morphedPositionAttribute = new Float32BufferAttribute( modifiedPosition, 3 );
	const morphedNormalAttribute = new Float32BufferAttribute( modifiedNormal, 3 );
	return {
		positionAttribute: positionAttribute,
		normalAttribute: normalAttribute,
		morphedPositionAttribute: morphedPositionAttribute,
		morphedNormalAttribute: morphedNormalAttribute
	};
}
function mergeGroups( geometry ) {
	if ( geometry.groups.length === 0 ) {
		console.warn( 'THREE.BufferGeometryUtils.mergeGroups(): No groups are defined. Nothing to merge.' );
		return geometry;
	}
	let groups = geometry.groups;
	groups = groups.sort( ( a, b ) => {
		if ( a.materialIndex !== b.materialIndex ) return a.materialIndex - b.materialIndex;
		return a.start - b.start;
	} );
	if ( geometry.getIndex() === null ) {
		const positionAttribute = geometry.getAttribute( 'position' );
		const indices = [];
		for ( let i = 0; i < positionAttribute.count; i += 3 ) {
			indices.push( i, i + 1, i + 2 );
		}
		geometry.setIndex( indices );
	}
	const index = geometry.getIndex();
	const newIndices = [];
	for ( let i = 0; i < groups.length; i ++ ) {
		const group = groups[ i ];
		const groupStart = group.start;
		const groupLength = groupStart + group.count;
		for ( let j = groupStart; j < groupLength; j ++ ) {
			newIndices.push( index.getX( j ) );
		}
	}
	geometry.dispose(); // Required to force buffer recreation
	geometry.setIndex( newIndices );
	let start = 0;
	for ( let i = 0; i < groups.length; i ++ ) {
		const group = groups[ i ];
		group.start = start;
		start += group.count;
	}
	let currentGroup = groups[ 0 ];
	geometry.groups = [ currentGroup ];
	for ( let i = 1; i < groups.length; i ++ ) {
		const group = groups[ i ];
		if ( currentGroup.materialIndex === group.materialIndex ) {
			currentGroup.count += group.count;
		} else {
			currentGroup = group;
			geometry.groups.push( currentGroup );
		}
	}
	return geometry;
}
function toCreasedNormals( geometry, creaseAngle = Math.PI / 3 /* 60 degrees */ ) {
	const creaseDot = Math.cos( creaseAngle );
	const hashMultiplier = ( 1 + 1e-10 ) * 1e2;
	const verts = [ new Vector3(), new Vector3(), new Vector3() ];
	const tempVec1 = new Vector3();
	const tempVec2 = new Vector3();
	const tempNorm = new Vector3();
	const tempNorm2 = new Vector3();
	function hashVertex( v ) {
		const x = ~ ~ ( v.x * hashMultiplier );
		const y = ~ ~ ( v.y * hashMultiplier );
		const z = ~ ~ ( v.z * hashMultiplier );
		return `${x},${y},${z}`;
	}
	const resultGeometry = geometry.index ? geometry.toNonIndexed() : geometry;
	const posAttr = resultGeometry.attributes.position;
	const vertexMap = {};
	for ( let i = 0, l = posAttr.count / 3; i < l; i ++ ) {
		const i3 = 3 * i;
		const a = verts[ 0 ].fromBufferAttribute( posAttr, i3 + 0 );
		const b = verts[ 1 ].fromBufferAttribute( posAttr, i3 + 1 );
		const c = verts[ 2 ].fromBufferAttribute( posAttr, i3 + 2 );
		tempVec1.subVectors( c, b );
		tempVec2.subVectors( a, b );
		const normal = new Vector3().crossVectors( tempVec1, tempVec2 ).normalize();
		for ( let n = 0; n < 3; n ++ ) {
			const vert = verts[ n ];
			const hash = hashVertex( vert );
			if ( ! ( hash in vertexMap ) ) {
				vertexMap[ hash ] = [];
			}
			vertexMap[ hash ].push( normal );
		}
	}
	const normalArray = new Float32Array( posAttr.count * 3 );
	const normAttr = new BufferAttribute( normalArray, 3, false );
	for ( let i = 0, l = posAttr.count / 3; i < l; i ++ ) {
		const i3 = 3 * i;
		const a = verts[ 0 ].fromBufferAttribute( posAttr, i3 + 0 );
		const b = verts[ 1 ].fromBufferAttribute( posAttr, i3 + 1 );
		const c = verts[ 2 ].fromBufferAttribute( posAttr, i3 + 2 );
		tempVec1.subVectors( c, b );
		tempVec2.subVectors( a, b );
		tempNorm.crossVectors( tempVec1, tempVec2 ).normalize();
		for ( let n = 0; n < 3; n ++ ) {
			const vert = verts[ n ];
			const hash = hashVertex( vert );
			const otherNormals = vertexMap[ hash ];
			tempNorm2.set( 0, 0, 0 );
			for ( let k = 0, lk = otherNormals.length; k < lk; k ++ ) {
				const otherNorm = otherNormals[ k ];
				if ( tempNorm.dot( otherNorm ) > creaseDot ) {
					tempNorm2.add( otherNorm );
				}
			}
			tempNorm2.normalize();
			normAttr.setXYZ( i3 + n, tempNorm2.x, tempNorm2.y, tempNorm2.z );
		}
	}
	resultGeometry.setAttribute( 'normal', normAttr );
	return resultGeometry;
}

return {deepCloneAttribute,deinterleaveAttribute,deinterleaveGeometry,computeMikkTSpaceTangents,mergeGeometries,mergeAttributes,interleaveAttributes,estimateBytesUsed,mergeVertices,toTrianglesDrawMode,computeMorphedAttributes,mergeGroups,toCreasedNormals}})();
const $18=(()=>{
const {mergeGeometries}=$19;
const HOLE_DEPTH = -0.18;
const LEG_RADIUS = 0.05;
const sharedResources = new WeakSet();
function isSharedResource(resource) {
    return resource != null && sharedResources.has(resource);
}
function markShared(resource) {
    sharedResources.add(resource);
}
const geoCache = new Map();
function cachedGeometry(key, make) {
    let g = geoCache.get(key);
    if (!g) {
        g = make();
        sharedResources.add(g);
        geoCache.set(key, g);
    }
    return g;
}
const matCache = new Map();
function cachedMaterial(key, make) {
    let m = matCache.get(key);
    if (!m) {
        m = make();
        sharedResources.add(m);
        matCache.set(key, m);
    }
    return m;
}
const proceduralTexCache = new Map();
function cachedProceduralTexture(key, paint, w, h) {
    if (proceduralTexCache.has(key)) return proceduralTexCache.get(key) ?? null;
    let tex = null;
    if (typeof document !== 'undefined') {
        const canvas = document.createElement('canvas');
        canvas.width = w;
        canvas.height = h;
        const ctx = canvas.getContext('2d');
        if (ctx) {
            paint(ctx, w, h);
            tex = new THREE.CanvasTexture(canvas);
            tex.wrapS = THREE.RepeatWrapping;
            tex.wrapT = THREE.RepeatWrapping;
            sharedResources.add(tex);
        }
    }
    proceduralTexCache.set(key, tex);
    return tex;
}
function mulberry32(seed) {
    let a = seed >>> 0;
    return ()=>{
        a = a + 0x6d2b79f5 | 0;
        let t = Math.imul(a ^ a >>> 15, 1 | a);
        t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
        return ((t ^ t >>> 14) >>> 0) / 4294967296;
    };
}
function noiseNormalTexture() {
    return cachedProceduralTexture('noise-normal', (ctx, w, h)=>{
        const img = ctx.createImageData(w, h);
        const rnd = mulberry32(0xab5);
        for(let i = 0; i < w * h; i++){
            img.data[i * 4 + 0] = 128 + Math.round((rnd() - 0.5) * 22);
            img.data[i * 4 + 1] = 128 + Math.round((rnd() - 0.5) * 22);
            img.data[i * 4 + 2] = 255;
            img.data[i * 4 + 3] = 255;
        }
        ctx.putImageData(img, 0, 0);
    }, 64, 64);
}
function brushedRoughnessTexture() {
    return cachedProceduralTexture('brushed-rough', (ctx, w, h)=>{
        ctx.fillStyle = '#f2f2f2';
        ctx.fillRect(0, 0, w, h);
        const rnd = mulberry32(0xb705);
        for(let y = 0; y < h; y++){
            const v = 205 + Math.floor(rnd() * 50);
            ctx.fillStyle = `rgb(${v},${v},${v})`;
            ctx.fillRect(0, y, w, 1);
        }
    }, 128, 128);
}
function plastic(color, roughness = 0.55, metalness = 0.05) {
    return cachedMaterial(`plastic:${color}:${roughness}:${metalness}`, ()=>{
        const m = new THREE.MeshPhysicalMaterial({
            color,
            roughness,
            metalness
        });
        const n = noiseNormalTexture();
        if (n) {
            m.normalMap = n;
            m.normalScale.set(0.18, 0.18);
        }
        return m;
    });
}
function metal(color = 0xdadee3, roughness = 0.3) {
    return cachedMaterial(`metal:${color}:${roughness}`, ()=>{
        const m = new THREE.MeshPhysicalMaterial({
            color,
            metalness: 1.0,
            roughness
        });
        m.envMapIntensity = 1.7;
        const r = brushedRoughnessTexture();
        if (r) m.roughnessMap = r;
        return m;
    });
}
function moldedEpoxy(color = 0x1a1a1c, roughness = 0.45) {
    return cachedMaterial(`epoxy:${color}:${roughness}`, ()=>{
        const m = new THREE.MeshPhysicalMaterial({
            color,
            roughness,
            metalness: 0.0,
            clearcoat: 0.25,
            clearcoatRoughness: 0.4
        });
        const n = noiseNormalTexture();
        if (n) {
            m.normalMap = n;
            m.normalScale.set(0.1, 0.1);
        }
        return m;
    });
}
function makeWireMaterial(colorHex) {
    const c = new THREE.Color(colorHex);
    return cachedMaterial(`wire:${c.getHexString()}`, ()=>{
        const m = new THREE.MeshPhysicalMaterial({
            color: c,
            roughness: 0.4,
            metalness: 0.0,
            clearcoat: 0.15,
            clearcoatRoughness: 0.35
        });
        return m;
    });
}
function mergeStatic(parts) {
    const byMat = new Map();
    const collect = (o, parent)=>{
        o.updateMatrix();
        const world = new THREE.Matrix4().multiplyMatrices(parent, o.matrix);
        const mesh = o;
        if (mesh.isMesh && mesh.geometry && !Array.isArray(mesh.material)) {
            const g = mesh.geometry.index ? mesh.geometry.toNonIndexed() : mesh.geometry.clone();
            g.applyMatrix4(world);
            const list = byMat.get(mesh.material);
            if (list) list.push(g);
            else byMat.set(mesh.material, [
                g
            ]);
        }
        for (const child of o.children)collect(child, world);
    };
    const identity = new THREE.Matrix4();
    for (const p of parts)collect(p, identity);
    const out = [];
    for (const [mat, geos] of byMat){
        const merged = geos.length === 1 ? geos[0] : mergeGeometries(geos, false);
        if (merged) {
            out.push(new THREE.Mesh(merged, mat));
        } else {
            for (const g of geos)out.push(new THREE.Mesh(g, mat));
        }
    }
    return out;
}
function bakeMergedGeometry(parts) {
    const useColor = parts.some((p)=>p.color !== undefined);
    let geos = parts.map((p)=>{
        const g = p.geometry.clone();
        if (p.matrix) g.applyMatrix4(p.matrix);
        if (useColor) {
            const c = new THREE.Color(p.color ?? 0xffffff);
            const n = g.getAttribute('position').count;
            const arr = new Float32Array(n * 4);
            for(let i = 0; i < n; i++){
                arr[i * 4] = c.r;
                arr[i * 4 + 1] = c.g;
                arr[i * 4 + 2] = c.b;
                arr[i * 4 + 3] = 1;
            }
            g.setAttribute('color', new THREE.BufferAttribute(arr, 4));
        }
        return g;
    });
    if (!geos.every((g)=>!!g.index)) {
        geos = geos.map((g)=>g.index ? g.toNonIndexed() : g);
    }
    const common = geos.map((g)=>new Set(Object.keys(g.attributes))).reduce((a, b)=>new Set([
            ...a
        ].filter((k)=>b.has(k))));
    for (const g of geos){
        for (const name of Object.keys(g.attributes)){
            if (!common.has(name)) g.deleteAttribute(name);
        }
    }
    const merged = mergeGeometries(geos, false);
    if (merged) return merged;
    return geos[0];
}
function roundedPath(points, fillet = 0.18) {
    const path = new THREE.CurvePath();
    if (points.length < 2) {
        const p = points[0] ?? new THREE.Vector3();
        path.add(new THREE.LineCurve3(p.clone(), p.clone().add(new THREE.Vector3(0, 0.01, 0))));
        return path;
    }
    let prev = points[0].clone();
    for(let i = 1; i < points.length - 1; i++){
        const cur = points[i];
        const next = points[i + 1];
        const dIn = cur.clone().sub(prev);
        const dOut = next.clone().sub(cur);
        const lIn = dIn.length();
        const lOut = dOut.length();
        if (lIn < 1e-6 || lOut < 1e-6) continue;
        const f = Math.min(fillet, lIn / 2, lOut / 2);
        const inPt = cur.clone().addScaledVector(dIn.normalize(), -f);
        const outPt = cur.clone().addScaledVector(dOut.normalize(), f);
        if (inPt.distanceTo(prev) > 1e-6) path.add(new THREE.LineCurve3(prev, inPt));
        path.add(new THREE.QuadraticBezierCurve3(inPt, cur.clone(), outPt));
        prev = outPt;
    }
    const last = points[points.length - 1].clone();
    if (last.distanceTo(prev) > 1e-6) path.add(new THREE.LineCurve3(prev, last));
    return path;
}
function legMesh(points, radius = LEG_RADIUS, material = metal()) {
    const path = roundedPath(points);
    const segments = Math.min(44, Math.max(16, points.length * 10));
    const geo = new THREE.TubeGeometry(path, segments, radius, 8, false);
    const group = new THREE.Group();
    group.add(new THREE.Mesh(geo, material));
    const capGeo = cachedGeometry(`legcap:${radius}`, ()=>new THREE.SphereGeometry(radius, 8, 6));
    for (const end of [
        points[0],
        points[points.length - 1]
    ]){
        if (end && end.y > 0.02) {
            const cap = new THREE.Mesh(capGeo, material);
            cap.position.copy(end);
            group.add(cap);
        }
    }
    return group;
}
function fromHole(pin, ...rest) {
    return [
        new THREE.Vector3(pin.x, HOLE_DEPTH, pin.z),
        ...rest
    ];
}
function pinLeg(pin, topY, radius = LEG_RADIUS) {
    const h = topY - HOLE_DEPTH;
    const geo = cachedGeometry(`pinleg:${radius}:${h.toFixed(3)}`, ()=>new THREE.CylinderGeometry(radius, radius, h, 8));
    const m = new THREE.Mesh(geo, metal());
    m.position.set(pin.x, HOLE_DEPTH + h / 2, pin.z);
    return m;
}
function gullWingLeg(pin, zc, opts = {}) {
    const enterY = opts.enterY ?? 0.55;
    const reach = Math.max(0.16, opts.reach ?? 0.28);
    const width = opts.width ?? 0.34;
    const ht = 0.045;
    const ch = 0.07;
    const geo = cachedGeometry(`gullwing:${reach.toFixed(2)}:${enterY.toFixed(2)}:${width}`, ()=>{
        const s = new THREE.Shape();
        s.moveTo(-reach, enterY - ht);
        s.lineTo(-ht, enterY - ht);
        s.lineTo(-ht, 0.04);
        s.lineTo(ht, 0.04);
        s.lineTo(ht, enterY + ht - ch);
        s.lineTo(ht - ch, enterY + ht);
        s.lineTo(-reach, enterY + ht);
        s.closePath();
        const g = new THREE.ExtrudeGeometry(s, {
            depth: width,
            bevelEnabled: false,
            curveSegments: 4
        });
        g.translate(0, 0, -width / 2);
        return g;
    });
    const group = new THREE.Group();
    const wing = new THREE.Mesh(geo, metal());
    const side = pin.z >= zc ? 1 : -1;
    wing.rotation.y = side > 0 ? -Math.PI / 2 : Math.PI / 2;
    wing.position.set(pin.x, 0, pin.z);
    group.add(wing);
    group.add(pinLeg(pin, 0.15, 0.06));
    return group;
}
function frameBetween(a, b) {
    const mid = a.clone().add(b).multiplyScalar(0.5);
    const d = b.clone().sub(a);
    d.y = 0;
    const dist = d.length();
    const dir = dist > 1e-6 ? d.multiplyScalar(1 / dist) : new THREE.Vector3(1, 0, 0);
    const perp = new THREE.Vector3(dir.z, 0, -dir.x);
    return {
        mid,
        dir,
        perp,
        angleY: Math.atan2(-dir.z, dir.x),
        dist
    };
}
function centroidOf(points) {
    const c = new THREE.Vector3();
    for (const p of points)c.add(p);
    if (points.length) c.divideScalar(points.length);
    return c;
}
const finite = (v)=>Number.isFinite(v.x) && Number.isFinite(v.y) && Number.isFinite(v.z);
function routedPoseFor(routed, pins, legCount) {
    if (!routed) return null;
    if (!finite(routed.bodyCenter) || !finite(routed.bodyDir)) return null;
    if (!Array.isArray(routed.waypoints) || routed.waypoints.length < legCount) return null;
    const dir = new THREE.Vector3(routed.bodyDir.x, routed.bodyDir.y, routed.bodyDir.z);
    if (dir.lengthSq() < 1e-8) return null;
    dir.normalize();
    const legs = [];
    for(let i = 0; i < legCount; i++){
        const pin = pins[i];
        const wp = routed.waypoints[i];
        if (!pin || !Array.isArray(wp) || wp.length < 2) return null;
        const path = [];
        for (const p of wp){
            if (!finite(p)) return null;
            const v = new THREE.Vector3(p.x, p.y, p.z);
            if (path.length === 0 || path[path.length - 1].distanceToSquared(v) > 1e-8) path.push(v);
        }
        if (path.length < 2) return null;
        const d0 = (path[0].x - pin.x) ** 2 + (path[0].z - pin.z) ** 2;
        const dn = (path[path.length - 1].x - pin.x) ** 2 + (path[path.length - 1].z - pin.z) ** 2;
        if (dn < d0) path.reverse();
        const start = path[0];
        const overHole = Math.hypot(start.x - pin.x, start.z - pin.z) < 1e-3;
        if (!overHole) path.unshift(new THREE.Vector3(pin.x, Math.min(start.y, 0.3), pin.z));
        if (path[0].y > HOLE_DEPTH + 1e-3) {
            path.unshift(new THREE.Vector3(pin.x, HOLE_DEPTH, pin.z));
        }
        legs.push(path);
    }
    const pose = routed.pose === 'vertical' || routed.pose !== 'span' && Math.abs(dir.y) > 0.6 ? 'vertical' : 'span';
    return {
        pose,
        center: new THREE.Vector3(routed.bodyCenter.x, routed.bodyCenter.y, routed.bodyCenter.z),
        dir,
        legs
    };
}
function routedAxialLength(rp) {
    const a = rp.legs[0]?.[rp.legs[0].length - 1];
    const b = rp.legs[rp.legs.length - 1]?.[rp.legs[rp.legs.length - 1].length - 1];
    if (!a || !b) return 0;
    return Math.abs(b.clone().sub(a).dot(rp.dir));
}
function extendIntoBody(path, center, axis, depth = 0.15) {
    const last = path[path.length - 1];
    if (!last) return;
    let inward;
    if (axis) {
        const s = last.clone().sub(center).dot(axis);
        inward = axis.clone().multiplyScalar(s >= 0 ? -1 : 1);
    } else {
        inward = center.clone().sub(last);
        if (inward.lengthSq() < 1e-8) return;
        inward.normalize();
    }
    path.push(last.clone().addScaledVector(inward, depth));
}
const X_AXIS = new THREE.Vector3(1, 0, 0);
function alignFrameToAxis(obj, center, dir) {
    obj.position.copy(center);
    obj.quaternion.setFromUnitVectors(X_AXIS, dir);
}
function yawOf(dir, fallback) {
    const h = Math.hypot(dir.x, dir.z);
    if (h < 0.2) return fallback;
    return Math.atan2(-dir.z / h, dir.x / h);
}
const texCache = new Map();
function textTexture(text, opts = {}) {
    const key = `${text}|${opts.w}|${opts.h}|${opts.font}|${opts.fg}|${opts.bg}`;
    if (texCache.has(key)) return texCache.get(key) ?? null;
    const tex = makeTextTexture(text, opts);
    if (tex) sharedResources.add(tex);
    texCache.set(key, tex);
    return tex;
}
function makeTextTexture(text, opts) {
    if (typeof document === 'undefined') return null;
    const w = opts.w ?? 256;
    const h = opts.h ?? 64;
    const canvas = document.createElement('canvas');
    canvas.width = w;
    canvas.height = h;
    const ctx = canvas.getContext('2d');
    if (!ctx) return null;
    if (opts.bg) {
        ctx.fillStyle = opts.bg;
        ctx.fillRect(0, 0, w, h);
    } else {
        ctx.clearRect(0, 0, w, h);
    }
    ctx.fillStyle = opts.fg ?? '#e8e8e8';
    ctx.font = opts.font ?? `bold ${Math.floor(h * 0.62)}px "Helvetica Neue", Arial, sans-serif`;
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.fillText(text, w / 2, h / 2 + 1);
    const tex = new THREE.CanvasTexture(canvas);
    tex.colorSpace = THREE.SRGBColorSpace;
    tex.anisotropy = 4;
    return tex;
}
function labelMaterial(text, opts = {}) {
    const tex = textTexture(text, opts);
    if (!tex) return null;
    return cachedMaterial(`label:${text}|${opts.w}|${opts.h}|${opts.font}|${opts.fg}|${opts.bg}`, ()=>new THREE.MeshBasicMaterial({
            map: tex,
            transparent: true,
            depthWrite: false
        }));
}
function topLabel(text, w, h, opts = {}) {
    const mat = labelMaterial(text, opts);
    if (!mat) return null;
    const geo = cachedGeometry(`toplabel:${w.toFixed(2)}x${h.toFixed(2)}`, ()=>{
        const g = new THREE.PlaneGeometry(w, h);
        g.rotateX(-Math.PI / 2);
        return g;
    });
    return new THREE.Mesh(geo, mat);
}
function etchedLabelMaterial(lines, aspect = 3.2) {
    if (typeof document === 'undefined') return null;
    const key = `etched:${lines.join('\x00')}|${aspect.toFixed(2)}`;
    const cached = matCache.get(key);
    if (cached) return cached;
    const w = 512;
    const h = Math.max(96, Math.round(w / aspect));
    const draw = (ctx, fg1, fg2, bg)=>{
        if (bg) {
            ctx.fillStyle = bg;
            ctx.fillRect(0, 0, w, h);
        } else {
            ctx.clearRect(0, 0, w, h);
        }
        ctx.textAlign = 'center';
        ctx.textBaseline = 'middle';
        const line2 = lines[1];
        ctx.fillStyle = fg1;
        ctx.font = `bold ${Math.floor(h * (line2 ? 0.4 : 0.52))}px "Helvetica Neue", Arial, sans-serif`;
        ctx.fillText(lines[0] ?? '', w / 2, h * (line2 ? 0.32 : 0.5));
        if (line2) {
            ctx.fillStyle = fg2;
            ctx.font = `${Math.floor(h * 0.24)}px "Helvetica Neue", Arial, sans-serif`;
            ctx.fillText(line2, w / 2, h * 0.72);
        }
    };
    const colorCanvas = document.createElement('canvas');
    colorCanvas.width = w;
    colorCanvas.height = h;
    const colorCtx = colorCanvas.getContext('2d');
    if (!colorCtx) return null;
    draw(colorCtx, '#c9c9cd', '#8e8e94', null);
    const map = new THREE.CanvasTexture(colorCanvas);
    map.colorSpace = THREE.SRGBColorSpace;
    map.anisotropy = 4;
    sharedResources.add(map);
    const bumpCanvas = document.createElement('canvas');
    bumpCanvas.width = w;
    bumpCanvas.height = h;
    const bumpCtx = bumpCanvas.getContext('2d');
    let bump = null;
    if (bumpCtx) {
        draw(bumpCtx, '#2c2c2c', '#3c3c3c', '#9e9e9e');
        bump = new THREE.CanvasTexture(bumpCanvas);
        sharedResources.add(bump);
    }
    const mat = new THREE.MeshStandardMaterial({
        map,
        transparent: true,
        depthWrite: false,
        roughness: 0.55,
        metalness: 0
    });
    if (bump) {
        mat.bumpMap = bump;
        mat.bumpScale = 0.6;
    }
    sharedResources.add(mat);
    matCache.set(key, mat);
    return mat;
}
function fakeLotCode(code) {
    let hsh = 0;
    for(let i = 0; i < code.length; i++)hsh = hsh * 33 + code.charCodeAt(i) | 0;
    hsh = Math.abs(hsh);
    const year = 21 + hsh % 5;
    const week = String(hsh % 52 + 1).padStart(2, '0');
    const lot = `${String.fromCharCode(65 + hsh % 26)}${hsh % 90 + 10}`;
    return `${year}${week} ${lot}`;
}
function shortLabel(entry) {
    const par = /\(([^)]+)\)/.exec(entry.label);
    if (par) return par[1];
    return entry.label.split(/\s+/)[0];
}
function formatHz(f) {
    if (!Number.isFinite(f)) return '? Hz';
    if (f >= 1e6) return `${trimNum(f / 1e6)} MHz`;
    if (f >= 1e3) return `${trimNum(f / 1e3)} kHz`;
    return `${trimNum(f)} Hz`;
}
function trimNum(v) {
    const s = v >= 100 ? v.toFixed(0) : v >= 10 ? v.toFixed(1) : v.toFixed(2);
    return s.includes('.') ? s.replace(/0+$/, '').replace(/\.$/, '') : s;
}
function nowMs() {
    return typeof performance !== 'undefined' ? performance.now() : Date.now();
}

return {HOLE_DEPTH,LEG_RADIUS,isSharedResource,markShared,cachedGeometry,cachedMaterial,noiseNormalTexture,brushedRoughnessTexture,plastic,metal,moldedEpoxy,makeWireMaterial,mergeStatic,bakeMergedGeometry,roundedPath,legMesh,fromHole,pinLeg,gullWingLeg,frameBetween,centroidOf,routedPoseFor,routedAxialLength,extendIntoBody,alignFrameToAxis,yawOf,textTexture,labelMaterial,topLabel,etchedLabelMaterial,fakeLotCode,shortLabel,formatHz,nowMs}})();
const $17=(()=>{
const {RAIL_Z,ROW_Z,allHoles,boardExtents,boardRowZs,holePosition,moduleOfCol,moduleSeamXs}=$13;
const {BOARD_SIZES,STRIP_ROWS,asBoardConfig,boardRowsOf}=$12;
const {noiseNormalTexture}=$18;
const BODY_THICKNESS = 1.2;
const CHANNEL_HALF_WIDTH = 0.5;
const CHANNEL_DEPTH = 0.45;
const FILLET = 0.07;
const CORNER_R = 0.55;
const HOLE_CUT = 0.34;
const RIM_OUTER = 0.4;
const RIM_INNER = 0.21;
const CHAMFER_DEPTH = 0.16;
const SHAFT_TAPER = 0.78;
const PLUG_TOP_Y = -0.3;
const PLUG_THICKNESS = 0.05;
const BUS_TOP_Z = 1.9;
const BUS_BOT_Z = 14.1;
const STRIPES = [
    {
        z: RAIL_Z['top+'] - 0.5,
        red: true
    },
    {
        z: RAIL_Z['top-'] + 0.5,
        red: false
    },
    {
        z: RAIL_Z['bot-'] - 0.5,
        red: false
    },
    {
        z: RAIL_Z['bot+'] + 0.5,
        red: true
    }
];
const RED = '#b23327';
const BLUE = '#3353b5';
const INK = '#56544c';
function slabShape(x0, x1, zA, zB, roundedEdge) {
    if (roundedEdge === 'none') return rectShape(x0, x1, zA, zB);
    const s = new THREE.Shape();
    const r = Math.min(CORNER_R, (x1 - x0) / 4, Math.abs(zB - zA) / 2);
    if (roundedEdge === 'a') {
        s.moveTo(x0 + r, zA);
        s.lineTo(x1 - r, zA);
        s.quadraticCurveTo(x1, zA, x1, zA + r);
        s.lineTo(x1, zB);
        s.lineTo(x0, zB);
        s.lineTo(x0, zA + r);
        s.quadraticCurveTo(x0, zA, x0 + r, zA);
    } else {
        s.moveTo(x0, zA);
        s.lineTo(x1, zA);
        s.lineTo(x1, zB - r);
        s.quadraticCurveTo(x1, zB, x1 - r, zB);
        s.lineTo(x0 + r, zB);
        s.quadraticCurveTo(x0, zB, x0, zB - r);
        s.lineTo(x0, zA);
    }
    return s;
}
function rectShape(x0, x1, zA, zB) {
    const s = new THREE.Shape();
    s.moveTo(x0, zA);
    s.lineTo(x1, zA);
    s.lineTo(x1, zB);
    s.lineTo(x0, zB);
    s.lineTo(x0, zA);
    return s;
}
function punchHoles(shape, holes) {
    for (const p of holes){
        const h = new THREE.Path();
        h.moveTo(p.x - HOLE_CUT, p.z - HOLE_CUT);
        h.lineTo(p.x + HOLE_CUT, p.z - HOLE_CUT);
        h.lineTo(p.x + HOLE_CUT, p.z + HOLE_CUT);
        h.lineTo(p.x - HOLE_CUT, p.z + HOLE_CUT);
        h.closePath();
        shape.holes.push(h);
    }
    return shape;
}
function slabGeometry(shape) {
    const geo = new THREE.ExtrudeGeometry(shape, {
        depth: BODY_THICKNESS - 2 * FILLET,
        bevelEnabled: true,
        bevelThickness: FILLET,
        bevelSize: FILLET,
        bevelSegments: 2,
        curveSegments: 6
    });
    geo.rotateX(Math.PI / 2);
    geo.translate(0, -FILLET, 0);
    return geo;
}
function railSpanX(railHoles) {
    const i = railHoles - 1;
    return {
        first: 2.5,
        last: 2.5 + i + Math.floor(i / 5)
    };
}
const SEAM_LINE_W = 0.12;
function paintSeams(ctx, d, px, style) {
    const X = (x)=>(x - d.minX) * px;
    const Y = (z)=>(z - d.minZ) * px;
    const w = SEAM_LINE_W * px;
    ctx.fillStyle = style;
    if (!d.first) ctx.fillRect(X(d.minX) - w / 2, Y(d.minZ), w, d.depth * px);
    if (!d.last) ctx.fillRect(X(d.minX + d.width) - w / 2, Y(d.minZ), w, d.depth * px);
    if (d.config.count > 1) {
        for (const z of [
            BUS_TOP_Z,
            BUS_BOT_Z
        ]){
            ctx.fillRect(X(d.minX), Y(z) - w / 2, d.width * px, w);
        }
    }
    if (d.rowSeams) {
        ctx.fillRect(X(d.minX), Y(d.minZ) - w / 2, d.width * px, w);
        ctx.fillRect(X(d.minX), Y(d.minZ + d.depth) - w / 2, d.width * px, w);
    }
}
function paintColor(ctx, d) {
    const { px } = d;
    const X = (x)=>(x - d.minX) * px;
    const Y = (z)=>(z - d.minZ) * px;
    const { size, count } = d.config;
    const { cols, railHoles, label, points } = BOARD_SIZES[size];
    const totalCols = cols * count;
    ctx.clearRect(0, 0, d.width * px, d.depth * px);
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.fillStyle = 'rgba(38,33,26,0.07)';
    for (const band of [
        {
            z0: 2.45,
            z1: 7.55
        },
        {
            z0: 8.45,
            z1: 13.55
        },
        {
            z0: -0.55,
            z1: 1.55
        },
        {
            z0: 14.45,
            z1: 16.55
        }
    ]){
        ctx.fillRect(X(0.3), Y(band.z0), (totalCols + 0.4) * px, (band.z1 - band.z0) * px);
    }
    const sliceMax = d.minX + d.width;
    for (const h of allHoles(d.config)){
        const p = holePosition(h);
        if (p.x < d.minX - 1 || p.x > sliceMax + 1) continue;
        const g = ctx.createRadialGradient(X(p.x), Y(p.z), 0.18 * px, X(p.x), Y(p.z), 0.46 * px);
        g.addColorStop(0, 'rgba(30,26,20,0.13)');
        g.addColorStop(1, 'rgba(30,26,20,0)');
        ctx.fillStyle = g;
        ctx.fillRect(X(p.x - 0.46), Y(p.z - 0.46), 0.92 * px, 0.92 * px);
    }
    const span = railSpanX(railHoles * count);
    const sx0 = span.first - 1.2;
    const sx1 = span.last + 1.2;
    for (const s of STRIPES){
        ctx.fillStyle = s.red ? RED : BLUE;
        ctx.globalAlpha = 0.92;
        ctx.fillRect(X(sx0), Y(s.z - 0.09), (sx1 - sx0) * px, 0.18 * px);
        ctx.globalAlpha = 1;
        ctx.fillStyle = 'rgba(0,0,0,0.38)';
        ctx.fillRect(X(sx0), Y(s.z - 0.09), (sx1 - sx0) * px, 0.045 * px);
        ctx.fillStyle = 'rgba(255,255,255,0.16)';
        ctx.fillRect(X(sx0), Y(s.z + 0.05), (sx1 - sx0) * px, 0.04 * px);
    }
    ctx.fillStyle = INK;
    ctx.font = `600 ${Math.round(0.56 * px)}px system-ui, "Segoe UI", sans-serif`;
    const colLabels = [
        1
    ];
    for(let c = 5; c <= totalCols; c += 5)colLabels.push(c);
    for (const col of colLabels){
        if (col < d.minX - 1 || col > sliceMax + 1) continue;
        ctx.fillText(String(col), X(col), Y(2.1));
        ctx.fillText(String(col), X(col), Y(13.9));
    }
    ctx.font = `600 ${Math.round(0.6 * px)}px system-ui, "Segoe UI", sans-serif`;
    for (const row of STRIP_ROWS){
        ctx.fillText(row, X(0), Y(ROW_Z[row]));
        ctx.fillText(row, X(totalCols + 1), Y(ROW_Z[row]));
    }
    ctx.font = `700 ${Math.round(0.8 * px)}px system-ui, "Segoe UI", sans-serif`;
    for (const s of STRIPES){
        ctx.fillStyle = s.red ? RED : BLUE;
        const sign = s.red ? '+' : '−';
        ctx.fillText(sign, X(sx0 - 0.6), Y(s.z));
        ctx.fillText(sign, X(sx1 + 0.6), Y(s.z));
    }
    paintSeams(ctx, d, px, 'rgba(24,21,16,0.45)');
    ctx.fillStyle = 'rgba(62,58,50,0.34)';
    if (d.first) {
        ctx.font = `700 ${Math.round(0.52 * px)}px system-ui, "Segoe UI", sans-serif`;
        ctx.textAlign = 'left';
        ctx.fillText('OHMLET', X(d.rigMinX + 1.6), Y(-1.02));
    }
    if (d.last) {
        ctx.textAlign = 'right';
        ctx.font = `600 ${Math.round(0.46 * px)}px system-ui, "Segoe UI", sans-serif`;
        const brand = count > 1 ? `${label.toUpperCase()} ×${count}` : label.toUpperCase();
        ctx.fillText(`${brand} · ${points * count} TIE POINTS`, X(d.rigMaxX - 1.6), Y(-1.02));
    }
}
function paintBump(ctx, d) {
    const px = d.px / 2;
    const X = (x)=>(x - d.minX) * px;
    const Y = (z)=>(z - d.minZ) * px;
    const { size, count } = d.config;
    const { railHoles, label, points } = BOARD_SIZES[size];
    ctx.fillStyle = '#808080';
    ctx.fillRect(0, 0, d.width * px, d.depth * px);
    const span = railSpanX(railHoles * count);
    const sx0 = span.first - 1.2;
    const sx1 = span.last + 1.2;
    ctx.fillStyle = '#565656';
    for (const s of STRIPES){
        ctx.fillRect(X(sx0), Y(s.z - 0.1), (sx1 - sx0) * px, 0.2 * px);
    }
    paintSeams(ctx, d, px, '#606060');
    ctx.fillStyle = '#b9b9b9';
    ctx.textBaseline = 'middle';
    if (d.first) {
        ctx.textAlign = 'left';
        ctx.font = `700 ${Math.round(0.52 * px)}px system-ui, "Segoe UI", sans-serif`;
        ctx.fillText('OHMLET', X(d.rigMinX + 1.6), Y(-1.02));
    }
    if (d.last) {
        ctx.textAlign = 'right';
        ctx.font = `600 ${Math.round(0.46 * px)}px system-ui, "Segoe UI", sans-serif`;
        const brand = count > 1 ? `${label.toUpperCase()} ×${count}` : label.toUpperCase();
        ctx.fillText(`${brand} · ${points * count} TIE POINTS`, X(d.rigMaxX - 1.6), Y(-1.02));
    }
}
function makeCanvas(w, h) {
    if (typeof document === 'undefined') return null;
    const canvas = document.createElement('canvas');
    canvas.width = Math.max(1, Math.ceil(w));
    canvas.height = Math.max(1, Math.ceil(h));
    return canvas;
}
function buildBoard(maxAnisotropy, configIn = 'standard') {
    const config = asBoardConfig(configIn);
    const { size, count } = config;
    const rows = boardRowsOf(config);
    const group = new THREE.Group();
    group.name = 'breadboard';
    const disposables = [];
    const track = (d)=>{
        disposables.push(d);
        return d;
    };
    const rowConfig = {
        size,
        count
    };
    const { minX, maxX, minZ, maxZ } = boardExtents(rowConfig);
    const bodyMat = track(new THREE.MeshPhysicalMaterial({
        color: 0xe9e5d8,
        roughness: 0.58,
        metalness: 0.0,
        clearcoat: 0.2,
        clearcoatRoughness: 0.55
    }));
    bodyMat.userData.bbStudioNoClearcoat = true;
    const noise = noiseNormalTexture();
    if (noise) {
        bodyMat.normalMap = noise;
        bodyMat.normalScale.set(0.22, 0.22);
    }
    const channelMat = track(new THREE.MeshPhysicalMaterial({
        color: 0xd0ccbe,
        roughness: 0.85,
        metalness: 0.0
    }));
    const chanMinZ = 8 - CHANNEL_HALF_WIDTH;
    const chanMaxZ = 8 + CHANNEL_HALF_WIDTH;
    const inset = FILLET;
    const floorHeight = BODY_THICKNESS - CHANNEL_DEPTH;
    const seams = moduleSeamXs(rowConfig);
    const slices = [];
    for(let k = 0; k < count; k++){
        slices.push({
            x0: k === 0 ? minX : seams[k - 1],
            x1: k === count - 1 ? maxX : seams[k]
        });
    }
    const rowGroups = boardRowZs(config).map((z, r)=>{
        const g = new THREE.Group();
        g.name = `board-row-${r}`;
        g.position.z = z;
        group.add(g);
        return g;
    });
    const moduleGroups = rowGroups.map((rg, r)=>slices.map((_, k)=>{
            const g = new THREE.Group();
            g.name = `board-module-${r}-${k + 1}`;
            rg.add(g);
            return g;
        }));
    const addSlab = (makeShape, outerEdge, parentOf)=>{
        const rounded = track(slabGeometry(makeShape(outerEdge)));
        const square = rows > 1 ? track(slabGeometry(makeShape('none'))) : null;
        for(let r = 0; r < rows; r++){
            const outer = outerEdge === 'a' ? r === 0 : r === rows - 1;
            const slab = new THREE.Mesh(outer || !square ? rounded : square, bodyMat);
            slab.castShadow = true;
            slab.receiveShadow = true;
            parentOf(r).add(slab);
        }
    };
    const addSlabAllRows = (geo, parentOf)=>{
        track(geo);
        for(let r = 0; r < rows; r++){
            const slab = new THREE.Mesh(geo, bodyMat);
            slab.castShadow = true;
            slab.receiveShadow = true;
            parentOf(r).add(slab);
        }
    };
    const addChannelFloor = (x0, x1, parentOf)=>{
        const geo = track(new THREE.BoxGeometry(x1 - x0, floorHeight, chanMaxZ - chanMinZ));
        for(let r = 0; r < rows; r++){
            const floor = new THREE.Mesh(geo, channelMat);
            floor.position.set((x0 + x1) / 2, -CHANNEL_DEPTH - floorHeight / 2, 8);
            floor.receiveShadow = true;
            parentOf(r).add(floor);
        }
    };
    const railTop = [];
    const railBot = [];
    const stripTop = slices.map(()=>[]);
    const stripBot = slices.map(()=>[]);
    for (const h of allHoles(rowConfig)){
        const p = holePosition(h);
        if (h.kind === 'rail') (p.z < 8 ? railTop : railBot).push(p);
        else (p.z < 8 ? stripTop : stripBot)[moduleOfCol(h.col, size) - 1].push(p);
    }
    if (count === 1) {
        addSlab((edge)=>punchHoles(slabShape(minX + inset, maxX - inset, minZ + inset, chanMinZ - inset, edge), railTop.concat(stripTop[0])), 'a', (r)=>moduleGroups[r][0]);
        addSlab((edge)=>punchHoles(slabShape(minX + inset, maxX - inset, chanMaxZ + inset, maxZ - inset, edge), railBot.concat(stripBot[0])), 'b', (r)=>moduleGroups[r][0]);
        addChannelFloor(minX + inset, maxX - inset, (r)=>moduleGroups[r][0]);
    } else {
        addSlab((edge)=>punchHoles(slabShape(minX + inset, maxX - inset, minZ + inset, BUS_TOP_Z - inset, edge), railTop), 'a', (r)=>rowGroups[r]);
        addSlab((edge)=>punchHoles(slabShape(minX + inset, maxX - inset, BUS_BOT_Z + inset, maxZ - inset, edge), railBot), 'b', (r)=>rowGroups[r]);
        for(let k = 0; k < count; k++){
            const x0 = slices[k].x0 + inset;
            const x1 = slices[k].x1 - inset;
            addSlabAllRows(slabGeometry(punchHoles(rectShape(x0, x1, BUS_TOP_Z + inset, chanMinZ - inset), stripTop[k])), (r)=>moduleGroups[r][k]);
            addSlabAllRows(slabGeometry(punchHoles(rectShape(x0, x1, chanMaxZ + inset, BUS_BOT_Z - inset), stripBot[k])), (r)=>moduleGroups[r][k]);
            addChannelFloor(x0, x1, (r)=>moduleGroups[r][k]);
        }
    }
    const SQRT2 = Math.SQRT2;
    const rimGeo = track(new THREE.CylinderGeometry(RIM_OUTER * SQRT2, RIM_INNER * SQRT2, CHAMFER_DEPTH, 4, 1, true));
    rimGeo.rotateY(Math.PI / 4);
    const rimMat = track(new THREE.MeshPhysicalMaterial({
        color: 0xcfc9ba,
        roughness: 0.8,
        metalness: 0.0,
        side: THREE.BackSide
    }));
    const rimTopY = -0.005;
    const shaftTopY = rimTopY - CHAMFER_DEPTH + 0.01;
    const shaftHeight = shaftTopY - PLUG_TOP_Y + 0.005;
    const shaftGeo = track(new THREE.CylinderGeometry(RIM_INNER * SQRT2, RIM_INNER * SHAFT_TAPER * SQRT2, shaftHeight, 4, 1, true));
    shaftGeo.rotateY(Math.PI / 4);
    const shaftMat = track(new THREE.MeshPhysicalMaterial({
        color: 0x17181c,
        roughness: 0.9,
        metalness: 0.0,
        side: THREE.BackSide
    }));
    const plugHalf = RIM_INNER * SHAFT_TAPER;
    const holeGeo = track(new THREE.BoxGeometry(plugHalf * 2, PLUG_THICKNESS, plugHalf * 2));
    const holeMat = track(new THREE.MeshPhysicalMaterial({
        color: 0x121316,
        roughness: 0.5,
        metalness: 0.35
    }));
    const mtx = new THREE.Matrix4();
    const addSockets = (positions, parentOf)=>{
        if (positions.length === 0) return;
        for(let r = 0; r < rows; r++){
            const rims = new THREE.InstancedMesh(rimGeo, rimMat, positions.length);
            rims.name = 'board-hole-rims';
            rims.receiveShadow = true;
            const shafts = new THREE.InstancedMesh(shaftGeo, shaftMat, positions.length);
            shafts.name = 'board-hole-shafts';
            const plugs = new THREE.InstancedMesh(holeGeo, holeMat, positions.length);
            plugs.name = 'board-holes';
            for(let i = 0; i < positions.length; i++){
                const p = positions[i];
                mtx.setPosition(p.x, rimTopY - CHAMFER_DEPTH / 2, p.z);
                rims.setMatrixAt(i, mtx);
                mtx.setPosition(p.x, shaftTopY - shaftHeight / 2, p.z);
                shafts.setMatrixAt(i, mtx);
                mtx.setPosition(p.x, PLUG_TOP_Y - PLUG_THICKNESS / 2, p.z);
                plugs.setMatrixAt(i, mtx);
            }
            rims.instanceMatrix.needsUpdate = true;
            shafts.instanceMatrix.needsUpdate = true;
            plugs.instanceMatrix.needsUpdate = true;
            parentOf(r).add(rims, shafts, plugs);
        }
    };
    if (count === 1) {
        addSockets(railTop.concat(stripTop[0], railBot, stripBot[0]), (r)=>moduleGroups[r][0]);
    } else {
        addSockets(railTop.concat(railBot), (r)=>rowGroups[r]);
        for(let k = 0; k < count; k++){
            addSockets(stripTop[k].concat(stripBot[k]), (r)=>moduleGroups[r][k]);
        }
    }
    const px = size === 'labxl' ? 24 : (globalThis.innerWidth < 700 ? 40 : 72);
    const depth = maxZ - minZ;
    for(let k = 0; k < count; k++){
        const sliceW = slices[k].x1 - slices[k].x0;
        const colorCanvas = makeCanvas(sliceW * px, depth * px);
        const colorCtx = colorCanvas?.getContext('2d') ?? null;
        if (!colorCanvas || !colorCtx) continue;
        const d = {
            config: rowConfig,
            minX: slices[k].x0,
            width: sliceW,
            minZ,
            depth,
            px,
            rigMinX: minX,
            rigMaxX: maxX,
            first: k === 0,
            last: k === count - 1,
            rowSeams: rows > 1
        };
        paintColor(colorCtx, d);
        const map = track(new THREE.CanvasTexture(colorCanvas));
        map.colorSpace = THREE.SRGBColorSpace;
        map.anisotropy = Math.max(1, maxAnisotropy);
        const decalMat = track(new THREE.MeshStandardMaterial({
            map,
            transparent: true,
            depthWrite: false,
            roughness: 0.62,
            metalness: 0
        }));
        const bumpCanvas = makeCanvas(sliceW * px / 2, depth * px / 2);
        const bumpCtx = bumpCanvas?.getContext('2d') ?? null;
        if (bumpCanvas && bumpCtx) {
            paintBump(bumpCtx, d);
            const bump = track(new THREE.CanvasTexture(bumpCanvas));
            bump.anisotropy = Math.max(1, maxAnisotropy);
            decalMat.bumpMap = bump;
            decalMat.bumpScale = 0.5;
        }
        const labelGeo = track(new THREE.PlaneGeometry(sliceW, depth));
        for(let r = 0; r < rows; r++){
            const labels = new THREE.Mesh(labelGeo, decalMat);
            labels.rotation.x = -Math.PI / 2;
            labels.position.set((slices[k].x0 + slices[k].x1) / 2, 0.015, (minZ + maxZ) / 2);
            labels.renderOrder = 2;
            moduleGroups[r][k].add(labels);
        }
    }
    return {
        group,
        size,
        config,
        modules: moduleGroups[0],
        rowGroups,
        moduleGroups,
        dispose () {
            for (const d of disposables)d.dispose();
            disposables.length = 0;
        }
    };
}

return {buildBoard}})();
const $21=(()=>{
const {paramOf}=$1;
const {BuildResult,alignFrameToAxis,bakeMergedGeometry,brushedRoughnessTexture,cachedGeometry,cachedMaterial,centroidOf,extendIntoBody,frameBetween,fromHole,labelMaterial,legMesh,markShared,mergeStatic,pinLeg,plastic,roundedPath,routedAxialLength,routedPoseFor,textTexture,yawOf}=$18;
const DIGIT_COLORS = [
    0x12100e,
    0x7b4a12,
    0xc62828,
    0xe65100,
    0xf2c230,
    0x2e7d32,
    0x1565c0,
    0x7b1fa2,
    0x8d8d8d,
    0xf5f5f5
];
const GOLD = 0xc9a227;
const SILVER = 0xc4c4c4;
function resistorBandColors(r) {
    if (!(r > 0) || !Number.isFinite(r)) {
        return [
            DIGIT_COLORS[0],
            DIGIT_COLORS[0],
            DIGIT_COLORS[0],
            GOLD
        ];
    }
    let exp = Math.floor(Math.log10(r));
    let m2 = Math.round(r / Math.pow(10, exp - 1));
    if (m2 >= 100) {
        m2 = Math.round(m2 / 10);
        exp += 1;
    }
    if (m2 < 10) m2 = 10;
    const d1 = Math.floor(m2 / 10);
    const d2 = m2 % 10;
    const mult = exp - 1;
    const multColor = mult >= 0 && mult <= 9 ? DIGIT_COLORS[mult] : mult === -1 ? GOLD : SILVER;
    return [
        DIGIT_COLORS[d1],
        DIGIT_COLORS[d2],
        multColor,
        GOLD
    ];
}
function resistorLacquer() {
    return cachedMaterial('res-ceramic', ()=>new THREE.MeshPhysicalMaterial({
            color: 0xb08a58,
            roughness: 0.38,
            metalness: 0,
            clearcoat: 0.55,
            clearcoatRoughness: 0.32
        }));
}
function bandPaint(color, metalness = 0) {
    return cachedMaterial(`res-band-paint:${color}:${metalness}`, ()=>new THREE.MeshPhysicalMaterial({
            color,
            roughness: 0.35,
            metalness,
            clearcoat: 0.5,
            clearcoatRoughness: 0.25
        }));
}
function flatBandPaint() {
    return cachedMaterial('res-band-paint-vc', ()=>new THREE.MeshPhysicalMaterial({
            color: 0xffffff,
            vertexColors: true,
            roughness: 0.35,
            metalness: 0,
            clearcoat: 0.5,
            clearcoatRoughness: 0.25
        }));
}
const RES_R_CAP = 0.4;
const RES_R_WAIST = 0.33;
const BAND_PROUD = 0.016;
const RES_LEAD_R = 0.06;
function resistorCapLen(L) {
    return Math.min(0.42, L * 0.24);
}
function resistorProfile(L) {
    const cl = resistorCapLen(L);
    return [
        [
            -L / 2,
            0.065
        ],
        [
            -L / 2 + cl * 0.14,
            RES_R_CAP * 0.82
        ],
        [
            -L / 2 + cl * 0.5,
            RES_R_CAP
        ],
        [
            -L / 2 + cl * 0.9,
            RES_R_CAP * 0.97
        ],
        [
            -L / 2 + cl * 1.45,
            RES_R_WAIST
        ],
        [
            L / 2 - cl * 1.45,
            RES_R_WAIST
        ],
        [
            L / 2 - cl * 0.9,
            RES_R_CAP * 0.97
        ],
        [
            L / 2 - cl * 0.5,
            RES_R_CAP
        ],
        [
            L / 2 - cl * 0.14,
            RES_R_CAP * 0.82
        ],
        [
            L / 2,
            0.065
        ]
    ];
}
function resistorRadiusAt(L, x) {
    const prof = resistorProfile(L);
    if (x <= prof[0][0]) return prof[0][1];
    for(let i = 1; i < prof.length; i++){
        if (x <= prof[i][0]) {
            const [x0, r0] = prof[i - 1];
            const [x1, r1] = prof[i];
            const t = x1 > x0 ? (x - x0) / (x1 - x0) : 1;
            return r0 + (r1 - r0) * t;
        }
    }
    return prof[prof.length - 1][1];
}
function resistorBandLayout(L) {
    const margin = resistorCapLen(L) * 0.5 + 0.1;
    const half = Math.max(0.2, L / 2 - margin);
    const w = THREE.MathUtils.clamp(half / 3.4, 0.09, 0.13);
    return {
        xs: [
            -0.78,
            -0.36,
            0.06,
            0.78
        ].map((fr)=>fr * half),
        w
    };
}
function resistorBandGeometry(L, bx, w) {
    return cachedGeometry(`res-band:${L.toFixed(2)}:${bx.toFixed(3)}:${w.toFixed(3)}`, ()=>{
        const x0 = bx - w / 2;
        const x1 = bx + w / 2;
        const pts = [
            new THREE.Vector2(resistorRadiusAt(L, x0) - 0.05, x0)
        ];
        const N = 5;
        for(let i = 0; i <= N; i++){
            const x = x0 + (x1 - x0) * i / N;
            pts.push(new THREE.Vector2(resistorRadiusAt(L, x) + BAND_PROUD, x));
        }
        pts.push(new THREE.Vector2(resistorRadiusAt(L, x1) - 0.05, x1));
        const g = new THREE.LatheGeometry(pts, 16);
        g.rotateZ(-Math.PI / 2);
        return g;
    });
}
function buildResistor(comp, entry, pins, routed) {
    const group = new THREE.Group();
    const [a, b] = [
        pins[0],
        pins[1]
    ];
    const f = frameBetween(a, b);
    const rp = routedPoseFor(routed, pins, 2);
    const bodyY = 0.55;
    const frame = new THREE.Group();
    let bodyLen;
    if (rp) {
        const span = routedAxialLength(rp);
        bodyLen = THREE.MathUtils.clamp(span > 0.05 ? span : 1.7, 0.9, 2.4);
        alignFrameToAxis(frame, rp.center, rp.dir);
    } else {
        bodyLen = THREE.MathUtils.clamp(f.dist - 0.8, 0.9, 2.4);
        frame.position.set(f.mid.x, bodyY, f.mid.z);
        frame.rotation.y = f.angleY;
    }
    const bodyGeo = cachedGeometry(`res-body:${bodyLen.toFixed(2)}`, ()=>{
        const pts = resistorProfile(bodyLen).map(([x, r])=>new THREE.Vector2(r, x));
        const lathe = new THREE.LatheGeometry(pts, 24);
        lathe.rotateZ(-Math.PI / 2);
        const collar = new THREE.CylinderGeometry(0.075, 0.15, 0.1, 12);
        collar.rotateZ(-Math.PI / 2);
        const atPlusEnd = new THREE.Matrix4().makeTranslation(bodyLen / 2 - 0.03, 0, 0);
        const atMinusEnd = new THREE.Matrix4().makeRotationY(Math.PI);
        atMinusEnd.setPosition(-(bodyLen / 2 - 0.03), 0, 0);
        return bakeMergedGeometry([
            {
                geometry: lathe
            },
            {
                geometry: collar,
                matrix: atPlusEnd
            },
            {
                geometry: collar,
                matrix: atMinusEnd
            }
        ]);
    });
    frame.add(new THREE.Mesh(bodyGeo, resistorLacquer()));
    const resistance = Number(paramOf(comp.params, entry, 'resistance') ?? 1000);
    const bands = resistorBandColors(resistance);
    const layout = resistorBandLayout(bodyLen);
    const flatBands = [];
    const metallicBands = new Map();
    for(let i = 0; i < 4; i++){
        if (bands[i] === GOLD || bands[i] === SILVER) {
            const list = metallicBands.get(bands[i]);
            if (list) list.push(i);
            else metallicBands.set(bands[i], [
                i
            ]);
        } else {
            flatBands.push({
                i,
                color: bands[i]
            });
        }
    }
    if (flatBands.length > 0) {
        const key = `res-bands:${bodyLen.toFixed(2)}:${flatBands.map((b)=>`${b.i}-${b.color.toString(16)}`).join('.')}`;
        const geo = cachedGeometry(key, ()=>bakeMergedGeometry(flatBands.map((b)=>({
                    geometry: resistorBandGeometry(bodyLen, layout.xs[b.i], layout.w),
                    color: b.color
                }))));
        frame.add(new THREE.Mesh(geo, flatBandPaint()));
    }
    for (const [color, indices] of metallicBands){
        const geo = indices.length === 1 ? resistorBandGeometry(bodyLen, layout.xs[indices[0]], layout.w) : cachedGeometry(`res-bands-met:${bodyLen.toFixed(2)}:${indices.join('.')}`, ()=>bakeMergedGeometry(indices.map((i)=>({
                    geometry: resistorBandGeometry(bodyLen, layout.xs[i], layout.w)
                }))));
        frame.add(new THREE.Mesh(geo, bandPaint(color, 0.8)));
    }
    const statics = [];
    group.add(frame);
    if (rp) {
        for (const leg of rp.legs){
            const path = leg.slice();
            extendIntoBody(path, rp.center, rp.dir, 0.18);
            statics.push(legMesh(path, RES_LEAD_R));
        }
    } else {
        const endA = f.mid.clone().addScaledVector(f.dir, -(bodyLen / 2 - 0.12)).setY(bodyY);
        const endB = f.mid.clone().addScaledVector(f.dir, bodyLen / 2 - 0.12).setY(bodyY);
        statics.push(legMesh(fromHole(a, new THREE.Vector3(a.x, bodyY, a.z), endA), RES_LEAD_R));
        statics.push(legMesh(fromHole(b, new THREE.Vector3(b.x, bodyY, b.z), endB), RES_LEAD_R));
    }
    for (const m of mergeStatic(statics))group.add(m);
    return {
        object: group,
        pinWorld: pins.map((p)=>p.clone())
    };
}
const DIODE_R = 0.28;
function diodeGlass() {
    return cachedMaterial('diode-glass', ()=>new THREE.MeshPhysicalMaterial({
            color: 0xd2932a,
            roughness: 0.05,
            metalness: 0,
            ior: 1.5,
            clearcoat: 1.0,
            clearcoatRoughness: 0.06,
            transparent: true,
            opacity: 0.62,
            depthWrite: true
        }));
}
function diodeProfile(L) {
    const sh = Math.min(0.26, L * 0.22);
    return [
        [
            -L / 2,
            0.07
        ],
        [
            -L / 2 + sh * 0.25,
            DIODE_R * 0.72
        ],
        [
            -L / 2 + sh * 0.6,
            DIODE_R * 0.95
        ],
        [
            -L / 2 + sh,
            DIODE_R
        ],
        [
            L / 2 - sh,
            DIODE_R
        ],
        [
            L / 2 - sh * 0.6,
            DIODE_R * 0.95
        ],
        [
            L / 2 - sh * 0.25,
            DIODE_R * 0.72
        ],
        [
            L / 2,
            0.07
        ]
    ];
}
function diodeRadiusAt(L, x) {
    const prof = diodeProfile(L);
    if (x <= prof[0][0]) return prof[0][1];
    for(let i = 1; i < prof.length; i++){
        if (x <= prof[i][0]) {
            const [x0, r0] = prof[i - 1];
            const [x1, r1] = prof[i];
            const t = x1 > x0 ? (x - x0) / (x1 - x0) : 1;
            return r0 + (r1 - r0) * t;
        }
    }
    return prof[prof.length - 1][1];
}
function diodeBandGeometry(L, bx, w) {
    return cachedGeometry(`diode-band:${L.toFixed(2)}:${bx.toFixed(3)}`, ()=>{
        const x0 = bx - w / 2;
        const x1 = bx + w / 2;
        const pts = [
            new THREE.Vector2(diodeRadiusAt(L, x0) - 0.05, x0)
        ];
        const N = 4;
        for(let i = 0; i <= N; i++){
            const x = x0 + (x1 - x0) * i / N;
            pts.push(new THREE.Vector2(diodeRadiusAt(L, x) + 0.016, x));
        }
        pts.push(new THREE.Vector2(diodeRadiusAt(L, x1) - 0.05, x1));
        const g = new THREE.LatheGeometry(pts, 16);
        g.rotateZ(-Math.PI / 2);
        return g;
    });
}
function buildDiode(comp, entry, pins, routed) {
    const group = new THREE.Group();
    const [a, k] = [
        pins[0],
        pins[1]
    ];
    const f = frameBetween(a, k);
    const rp = routedPoseFor(routed, pins, 2);
    const bodyY = 0.45;
    const frame = new THREE.Group();
    let bodyLen;
    if (rp) {
        const span = routedAxialLength(rp);
        bodyLen = THREE.MathUtils.clamp(span > 0.05 ? span : 1.0, 0.7, 1.3);
        alignFrameToAxis(frame, rp.center, rp.dir);
    } else {
        bodyLen = THREE.MathUtils.clamp(f.dist - 0.8, 0.7, 1.3);
        frame.position.set(f.mid.x, bodyY, f.mid.z);
        frame.rotation.y = f.angleY;
    }
    const slugMetal = cachedMaterial('diode-slug', ()=>{
        const m = new THREE.MeshPhysicalMaterial({
            color: 0xb4b6ba,
            metalness: 1.0,
            roughness: 0.32
        });
        const r = brushedRoughnessTexture();
        if (r) m.roughnessMap = r;
        return m;
    });
    const slugGeo = cachedGeometry(`diode-slug-geo:${bodyLen.toFixed(2)}`, ()=>{
        const g = new THREE.CylinderGeometry(0.1, 0.1, bodyLen * 0.3, 10);
        g.rotateZ(Math.PI / 2);
        return g;
    });
    const frameStatics = [];
    for (const s of [
        -1,
        1
    ]){
        const slug = new THREE.Mesh(slugGeo, slugMetal);
        slug.position.x = s * (bodyLen / 2 - bodyLen * 0.15 - 0.04);
        frameStatics.push(slug);
    }
    const dieGeo = cachedGeometry('diode-die', ()=>{
        const g = new THREE.CylinderGeometry(0.13, 0.13, 0.09, 10);
        g.rotateZ(Math.PI / 2);
        return g;
    });
    const die = new THREE.Mesh(dieGeo, cachedMaterial('diode-die-mat', ()=>new THREE.MeshStandardMaterial({
            color: 0x17130e,
            roughness: 0.35,
            metalness: 0.2
        })));
    const dieX = bodyLen / 2 - bodyLen * 0.3 - 0.1;
    die.position.x = dieX;
    frameStatics.push(die);
    const whiskerGeo = cachedGeometry(`diode-whisker:${bodyLen.toFixed(2)}`, ()=>{
        const x0 = -(bodyLen / 2 - bodyLen * 0.3 - 0.04);
        const curve = new THREE.QuadraticBezierCurve3(new THREE.Vector3(x0, 0.02, 0), new THREE.Vector3((x0 + dieX) / 2, 0.12, 0.03), new THREE.Vector3(dieX - 0.06, 0.0, 0));
        return new THREE.TubeGeometry(curve, 12, 0.022, 5, false);
    });
    frameStatics.push(new THREE.Mesh(whiskerGeo, slugMetal));
    for (const m of mergeStatic(frameStatics))frame.add(m);
    const bodyGeo = cachedGeometry(`diode-body:${bodyLen.toFixed(2)}`, ()=>{
        const pts = diodeProfile(bodyLen).map(([x, r])=>new THREE.Vector2(r, x));
        const g = new THREE.LatheGeometry(pts, 20);
        g.rotateZ(-Math.PI / 2);
        return g;
    });
    frame.add(new THREE.Mesh(bodyGeo, diodeGlass()));
    const band = new THREE.Mesh(diodeBandGeometry(bodyLen, bodyLen / 2 - Math.min(0.26, bodyLen * 0.22) - 0.09, 0.14), bandPaint(0x191310));
    frame.add(band);
    group.add(frame);
    const statics = [];
    if (rp) {
        for (const leg of rp.legs){
            const path = leg.slice();
            extendIntoBody(path, rp.center, rp.dir, 0.15);
            statics.push(legMesh(path, 0.055));
        }
    } else {
        const endA = f.mid.clone().addScaledVector(f.dir, -(bodyLen / 2 - 0.1)).setY(bodyY);
        const endK = f.mid.clone().addScaledVector(f.dir, bodyLen / 2 - 0.1).setY(bodyY);
        statics.push(legMesh(fromHole(a, new THREE.Vector3(a.x, bodyY, a.z), endA), 0.055));
        statics.push(legMesh(fromHole(k, new THREE.Vector3(k.x, bodyY, k.z), endK), 0.055));
    }
    for (const m of mergeStatic(statics))group.add(m);
    return {
        object: group,
        pinWorld: pins.map((p)=>p.clone())
    };
}
function buildCapacitor(comp, entry, pins, routed) {
    const polarized = paramOf(comp.params, entry, 'polarized') === true;
    return polarized ? buildElectrolytic(comp, entry, pins, routed) : buildCeramicDisc(comp, entry, pins, routed);
}
function capCode(farads) {
    if (!(farads > 0) || !Number.isFinite(farads)) return '104';
    const pF = farads * 1e12;
    const exp = Math.max(0, Math.floor(Math.log10(pF)) - 1);
    let mant = Math.round(pF / 10 ** exp);
    if (mant >= 100) return `${Math.round(mant / 10)}${exp + 1}`;
    if (mant < 10 && exp === 0) mant *= 10;
    return `${mant}${exp}`;
}
function discGlaze() {
    return cachedMaterial('cap-glaze', ()=>new THREE.MeshPhysicalMaterial({
            color: 0xd08a2e,
            roughness: 0.42,
            metalness: 0,
            clearcoat: 0.55,
            clearcoatRoughness: 0.22
        }));
}
function buildCeramicDisc(comp, entry, pins, routed) {
    const group = new THREE.Group();
    const [a, b] = [
        pins[0],
        pins[1]
    ];
    const f = frameBetween(a, b);
    const rp = routedPoseFor(routed, pins, 2);
    const discR = 0.55;
    const discY = 0.75;
    const frame = new THREE.Group();
    if (rp) {
        frame.position.set(rp.center.x, Math.max(discY, rp.center.y), rp.center.z);
        frame.rotation.y = yawOf(rp.dir, f.angleY);
    } else {
        frame.position.set(f.mid.x, discY, f.mid.z);
        frame.rotation.y = f.angleY;
    }
    const discGeo = cachedGeometry('cap-disc', ()=>{
        const g = new THREE.SphereGeometry(discR, 24, 14);
        g.scale(1, 1, 0.3);
        return g;
    });
    frame.add(new THREE.Mesh(discGeo, discGlaze()));
    const code = capCode(Number(paramOf(comp.params, entry, 'capacitance') ?? 1e-7));
    const lblMat = labelMaterial(code, {
        w: 128,
        h: 80,
        fg: '#3a2a14'
    });
    if (lblMat) {
        const lblGeo = cachedGeometry('cap-disc-label', ()=>new THREE.PlaneGeometry(0.62, 0.4));
        for (const s of [
            1,
            -1
        ]){
            const lbl = new THREE.Mesh(lblGeo, lblMat);
            lbl.position.set(0, 0.05, s * (discR * 0.3 + 0.035));
            if (s < 0) lbl.rotation.y = Math.PI;
            frame.add(lbl);
        }
    }
    group.add(frame);
    const statics = [];
    if (rp) {
        for (const leg of rp.legs){
            const path = leg.slice();
            extendIntoBody(path, frame.position, null, 0.25);
            statics.push(legMesh(path));
        }
    } else {
        const inset = Math.min(0.25, Math.max(0.1, f.dist * 0.25));
        for (const [pin, side] of [
            [
                a,
                -1
            ],
            [
                b,
                1
            ]
        ]){
            const entryPt = f.mid.clone().addScaledVector(f.dir, side * inset).setY(0.5);
            statics.push(legMesh(fromHole(pin, new THREE.Vector3(pin.x, 0.25, pin.z), entryPt)));
        }
    }
    for (const m of mergeStatic(statics))group.add(m);
    return {
        object: group,
        pinWorld: pins.map((p)=>p.clone())
    };
}
const CAN_R = 0.55;
const CAN_H = 1.34;
function sleeveMaterial(uF) {
    return cachedMaterial(`cap-sleeve-mat:${uF}`, ()=>{
        if (typeof document === 'undefined') {
            return new THREE.MeshPhysicalMaterial({
                color: 0x14171c,
                roughness: 0.4,
                side: THREE.DoubleSide
            });
        }
        const W = 512;
        const H = 256;
        const canvas = document.createElement('canvas');
        canvas.width = W;
        canvas.height = H;
        const ctx = canvas.getContext('2d');
        ctx.fillStyle = '#10141d';
        ctx.fillRect(0, 0, W, H);
        const sw = Math.round(W * 0.045);
        ctx.fillStyle = '#b9bec6';
        ctx.fillRect(0, 0, sw, H);
        ctx.fillRect(W - sw, 0, sw, H);
        ctx.fillStyle = '#10141d';
        const mw = Math.round(sw * 1.1);
        const mh = Math.max(3, Math.round(H * 0.035));
        for (const y of [
            0.14,
            0.38,
            0.62,
            0.86
        ]){
            ctx.fillRect(Math.round(sw * 0.5 - mw / 2), Math.round(H * y - mh / 2), mw, mh);
            ctx.fillRect(Math.round(W - sw * 0.5 - mw / 2), Math.round(H * y - mh / 2), mw, mh);
        }
        ctx.fillStyle = '#e2e6ec';
        ctx.textAlign = 'center';
        ctx.textBaseline = 'middle';
        for (const u of [
            0.2,
            0.5,
            0.8
        ]){
            ctx.save();
            ctx.translate(W * u, H * 0.5);
            ctx.rotate(Math.PI / 2);
            ctx.font = `bold ${Math.round(H * 0.2)}px Arial, sans-serif`;
            ctx.fillText(`${uF} 25V`, 0, 0);
            ctx.restore();
        }
        const tex = new THREE.CanvasTexture(canvas);
        tex.colorSpace = THREE.SRGBColorSpace;
        tex.anisotropy = 4;
        markShared(tex);
        return new THREE.MeshPhysicalMaterial({
            map: tex,
            roughness: 0.5,
            metalness: 0,
            clearcoat: 0.12,
            clearcoatRoughness: 0.45,
            envMapIntensity: 0.55,
            side: THREE.DoubleSide
        });
    });
}
function kScoreTopMaterial() {
    return cachedMaterial('cap-kscore', ()=>{
        if (typeof document === 'undefined') {
            return new THREE.MeshPhysicalMaterial({
                color: 0xc9cdd1,
                metalness: 0.9,
                roughness: 0.3
            });
        }
        const S = 256;
        const draw = (ctx, bg0, bg1, line)=>{
            const g = ctx.createRadialGradient(S / 2, S / 2, S * 0.1, S / 2, S / 2, S * 0.5);
            g.addColorStop(0, bg0);
            g.addColorStop(1, bg1);
            ctx.fillStyle = g;
            ctx.fillRect(0, 0, S, S);
            ctx.strokeStyle = line;
            ctx.lineCap = 'round';
            ctx.lineWidth = S * 0.045;
            ctx.beginPath();
            ctx.moveTo(S / 2, S * 0.12);
            ctx.lineTo(S / 2, S * 0.88);
            ctx.moveTo(S / 2, S / 2);
            ctx.lineTo(S * 0.14, S * 0.26);
            ctx.moveTo(S / 2, S / 2);
            ctx.lineTo(S * 0.86, S * 0.26);
            ctx.stroke();
        };
        const colorCanvas = document.createElement('canvas');
        colorCanvas.width = S;
        colorCanvas.height = S;
        const cctx = colorCanvas.getContext('2d');
        draw(cctx, '#d3d7da', '#aeb3b8', '#878c91');
        const map = new THREE.CanvasTexture(colorCanvas);
        map.colorSpace = THREE.SRGBColorSpace;
        map.anisotropy = 4;
        markShared(map);
        const bumpCanvas = document.createElement('canvas');
        bumpCanvas.width = S;
        bumpCanvas.height = S;
        const bctx = bumpCanvas.getContext('2d');
        draw(bctx, '#c8c8c8', '#b4b4b4', '#3a3a3a');
        const bump = new THREE.CanvasTexture(bumpCanvas);
        markShared(bump);
        const m = new THREE.MeshPhysicalMaterial({
            map,
            bumpMap: bump,
            bumpScale: 0.8,
            metalness: 0.9,
            roughness: 0.32
        });
        return m;
    });
}
function buildElectrolytic(comp, entry, pins, routed) {
    const group = new THREE.Group();
    const [a, b] = [
        pins[0],
        pins[1]
    ];
    const f = frameBetween(a, b);
    const rp = routedPoseFor(routed, pins, 2);
    const baseY = 0.2;
    const frame = new THREE.Group();
    if (rp) {
        frame.position.set(rp.center.x, Math.max(baseY + CAN_H / 2, rp.center.y), rp.center.z);
        frame.rotation.y = yawOf(rp.dir, f.angleY);
    } else {
        frame.position.set(f.mid.x, baseY + CAN_H / 2, f.mid.z);
        frame.rotation.y = f.angleY;
    }
    const aluminum = cachedMaterial('cap-aluminum', ()=>new THREE.MeshPhysicalMaterial({
            color: 0xd4d8dc,
            metalness: 0.9,
            roughness: 0.3
        }));
    const canGeo = cachedGeometry('cap-can', ()=>{
        const pts = [
            new THREE.Vector2(0, 0),
            new THREE.Vector2(0.3, 0),
            new THREE.Vector2(CAN_R - 0.06, 0.02),
            new THREE.Vector2(CAN_R, 0.12),
            new THREE.Vector2(CAN_R, CAN_H * 0.78),
            new THREE.Vector2(CAN_R - 0.09, CAN_H * 0.84),
            new THREE.Vector2(CAN_R, CAN_H * 0.9),
            new THREE.Vector2(CAN_R, CAN_H - 0.06),
            new THREE.Vector2(CAN_R - 0.04, CAN_H - 0.015),
            new THREE.Vector2(CAN_R - 0.1, CAN_H),
            new THREE.Vector2(0, CAN_H)
        ];
        const g = new THREE.LatheGeometry(pts, 28);
        g.translate(0, -CAN_H / 2, 0);
        return g;
    });
    frame.add(new THREE.Mesh(canGeo, aluminum));
    const topGeo = cachedGeometry('cap-top', ()=>{
        const g = new THREE.CircleGeometry(CAN_R - 0.13, 24);
        g.rotateX(-Math.PI / 2);
        return g;
    });
    const top = new THREE.Mesh(topGeo, kScoreTopMaterial());
    top.position.y = CAN_H / 2 + 0.012;
    frame.add(top);
    const sleeveGeo = cachedGeometry('cap-sleeve', ()=>{
        const r = CAN_R + 0.022;
        const pts = [
            new THREE.Vector2(r, 0.05),
            new THREE.Vector2(r, CAN_H * 0.78),
            new THREE.Vector2(r - 0.09, CAN_H * 0.84),
            new THREE.Vector2(r, CAN_H * 0.9),
            new THREE.Vector2(r, CAN_H * 0.94),
            new THREE.Vector2(CAN_R - 0.02, CAN_H * 0.965)
        ];
        const g = new THREE.LatheGeometry(pts, 28);
        g.translate(0, -CAN_H / 2, 0);
        return g;
    });
    const uF = Number(paramOf(comp.params, entry, 'capacitance') ?? 1e-4) * 1e6;
    const uFLabel = uF >= 1 ? `${Math.round(uF)}µF` : `${Math.round(uF * 1000)}nF`;
    const sleeve = new THREE.Mesh(sleeveGeo, sleeveMaterial(uFLabel));
    frame.add(sleeve);
    group.add(frame);
    const statics = [];
    if (rp) {
        for (const leg of rp.legs){
            const path = leg.slice();
            extendIntoBody(path, frame.position, null, 0.25);
            statics.push(legMesh(path));
        }
    } else {
        const inset = Math.min(0.25, Math.max(0.1, f.dist * 0.25));
        for (const [pin, side] of [
            [
                a,
                -1
            ],
            [
                b,
                1
            ]
        ]){
            const entryPt = f.mid.clone().addScaledVector(f.dir, side * inset).setY(baseY + 0.1);
            statics.push(legMesh(fromHole(pin, new THREE.Vector3(pin.x, 0.12, pin.z), entryPt)));
        }
    }
    for (const m of mergeStatic(statics))group.add(m);
    return {
        object: group,
        pinWorld: pins.map((p)=>p.clone())
    };
}
class HelixCurve extends THREE.Curve {
    len;
    radius;
    turns;
    constructor(len, radius, turns){
        super(), this.len = len, this.radius = radius, this.turns = turns;
    }
    getPoint(t, target = new THREE.Vector3()) {
        const ang = this.turns * Math.PI * 2 * t;
        return target.set(-this.len / 2 + this.len * t, Math.cos(ang) * this.radius, Math.sin(ang) * this.radius);
    }
}
const IND_FLANGE_R = 0.4;
const IND_WAIST_R = 0.26;
const IND_WIRE_R = 0.06;
function enamelCopper() {
    return cachedMaterial('copper', ()=>new THREE.MeshPhysicalMaterial({
            color: 0xb06a2d,
            metalness: 1.0,
            roughness: 0.22,
            clearcoat: 0.55,
            clearcoatRoughness: 0.12
        }));
}
function buildInductor(comp, entry, pins, routed) {
    const group = new THREE.Group();
    const [a, b] = [
        pins[0],
        pins[1]
    ];
    const f = frameBetween(a, b);
    const rp = routedPoseFor(routed, pins, 2);
    const axisY = 0.62;
    const frame = new THREE.Group();
    let coilLen;
    if (rp) {
        const span = routedAxialLength(rp);
        coilLen = THREE.MathUtils.clamp(span > 0.05 ? span : 1.8, 1.2, 2.6);
        alignFrameToAxis(frame, rp.center, rp.dir);
    } else {
        coilLen = THREE.MathUtils.clamp(f.dist - 1.0, 1.2, 2.6);
        frame.position.set(f.mid.x, axisY, f.mid.z);
        frame.rotation.y = f.angleY;
    }
    const ferrite = cachedMaterial('ferrite', ()=>new THREE.MeshPhysicalMaterial({
            color: 0x3a3a40,
            roughness: 0.45,
            metalness: 0,
            clearcoat: 0.18,
            clearcoatRoughness: 0.4
        }));
    const coreGeo = cachedGeometry(`ind-core:${coilLen.toFixed(2)}`, ()=>{
        const L = coilLen;
        const pts = [
            new THREE.Vector2(0.07, -L / 2),
            new THREE.Vector2(IND_FLANGE_R * 0.88, -L / 2 + 0.02),
            new THREE.Vector2(IND_FLANGE_R, -L / 2 + 0.07),
            new THREE.Vector2(IND_FLANGE_R, -L / 2 + 0.18),
            new THREE.Vector2(IND_WAIST_R, -L / 2 + 0.24),
            new THREE.Vector2(IND_WAIST_R, L / 2 - 0.24),
            new THREE.Vector2(IND_FLANGE_R, L / 2 - 0.18),
            new THREE.Vector2(IND_FLANGE_R, L / 2 - 0.07),
            new THREE.Vector2(IND_FLANGE_R * 0.88, L / 2 - 0.02),
            new THREE.Vector2(0.07, L / 2)
        ];
        const g = new THREE.LatheGeometry(pts, 20);
        g.rotateZ(-Math.PI / 2);
        return g;
    });
    frame.add(new THREE.Mesh(coreGeo, ferrite));
    const windowLen = coilLen - 0.56;
    const turns = Math.max(6, Math.floor(windowLen / (IND_WIRE_R * 2 + 0.015)));
    const coilR = IND_WAIST_R + IND_WIRE_R + 0.005;
    const coilGeo = cachedGeometry(`coil:${coilLen.toFixed(2)}:${turns}`, ()=>{
        const curve = new HelixCurve(windowLen * 0.92, coilR, turns);
        return new THREE.TubeGeometry(curve, turns * 12, IND_WIRE_R, 6, false);
    });
    const copper = enamelCopper();
    const copperParts = new THREE.Group();
    copperParts.position.copy(frame.position);
    copperParts.quaternion.copy(frame.quaternion);
    copperParts.add(new THREE.Mesh(coilGeo, copper));
    const coilCapGeo = cachedGeometry('coil-cap', ()=>new THREE.SphereGeometry(0.068, 8, 6));
    const helixEndLocal = (s)=>new THREE.Vector3(s * windowLen * 0.92 / 2, coilR, 0);
    for (const s of [
        -1,
        1
    ]){
        const cap = new THREE.Mesh(coilCapGeo, copper);
        cap.position.copy(helixEndLocal(s));
        copperParts.add(cap);
    }
    group.add(frame);
    const helixEndWorld = (s)=>helixEndLocal(s).applyQuaternion(frame.quaternion).add(frame.position);
    const statics = [
        copperParts
    ];
    if (rp) {
        for (const leg of rp.legs){
            const path = leg.slice();
            const last = path[path.length - 1];
            const endPt = last.distanceToSquared(helixEndWorld(-1)) <= last.distanceToSquared(helixEndWorld(1)) ? helixEndWorld(-1) : helixEndWorld(1);
            if (last.distanceToSquared(endPt) > 1e-6) path.push(endPt);
            statics.push(legMesh(path, 0.05, copper));
        }
    } else {
        const topY = axisY + coilR;
        const endA = f.mid.clone().addScaledVector(f.dir, -windowLen / 2).setY(topY);
        const endB = f.mid.clone().addScaledVector(f.dir, windowLen / 2).setY(topY);
        statics.push(legMesh(fromHole(a, new THREE.Vector3(a.x, topY, a.z), endA), 0.05, copper));
        statics.push(legMesh(fromHole(b, new THREE.Vector3(b.x, topY, b.z), endB), 0.05, copper));
    }
    for (const m of mergeStatic(statics))group.add(m);
    return {
        object: group,
        pinWorld: pins.map((p)=>p.clone())
    };
}
function knurledScrewGeometry() {
    return cachedGeometry('pot-screw', ()=>{
        const R = 0.4;
        const teeth = 24;
        const shape = new THREE.Shape();
        for(let i = 0; i <= teeth * 2; i++){
            const ang = i / (teeth * 2) * Math.PI * 2;
            const r = i % 2 === 0 ? R : R * 0.88;
            const x = Math.cos(ang) * r;
            const y = Math.sin(ang) * r;
            if (i === 0) shape.moveTo(x, y);
            else shape.lineTo(x, y);
        }
        shape.closePath();
        const slot = new THREE.Path();
        slot.moveTo(-0.31, -0.08);
        slot.lineTo(0.31, -0.08);
        slot.lineTo(0.31, 0.08);
        slot.lineTo(-0.31, 0.08);
        slot.closePath();
        shape.holes.push(slot);
        const g = new THREE.ExtrudeGeometry(shape, {
            depth: 0.3,
            bevelEnabled: false,
            curveSegments: 2
        });
        g.rotateX(-Math.PI / 2);
        return g;
    });
}
function brass() {
    return cachedMaterial('brass', ()=>{
        const m = new THREE.MeshPhysicalMaterial({
            color: 0xa8894e,
            metalness: 1.0,
            roughness: 0.48
        });
        const r = brushedRoughnessTexture();
        if (r) m.roughnessMap = r;
        return m;
    });
}
function buildPotentiometer(comp, entry, pins) {
    const group = new THREE.Group();
    const c = centroidOf(pins);
    const f = frameBetween(pins[0], pins[2] ?? pins[pins.length - 1]);
    const w = 3.75;
    const d = 3.75;
    const baseY = 0.12;
    const h = 1.45;
    const topY = baseY + h;
    const bv = 0.09;
    const frame = new THREE.Group();
    frame.position.set(c.x, 0, c.z);
    frame.rotation.y = f.angleY;
    const bodyBlue = plastic(0x35588f, 0.62);
    const bodyGeo = cachedGeometry(`pot-body:${w.toFixed(2)}:${d.toFixed(2)}`, ()=>{
        const shape = new THREE.Shape();
        const hw = w / 2 - bv;
        const hd = d / 2 - bv;
        shape.moveTo(-hw, -hd);
        shape.lineTo(hw, -hd);
        shape.lineTo(hw, hd);
        shape.lineTo(-hw, hd);
        shape.closePath();
        const g = new THREE.ExtrudeGeometry(shape, {
            depth: h - 2 * bv,
            bevelEnabled: true,
            bevelThickness: bv,
            bevelSize: bv,
            bevelSegments: 2,
            curveSegments: 2
        });
        g.rotateX(-Math.PI / 2);
        g.translate(0, bv, 0);
        return g;
    });
    const body = new THREE.Mesh(bodyGeo, bodyBlue);
    body.position.y = baseY;
    const frameStatics = [
        body
    ];
    const screwX = -w / 2 + 0.78;
    const screwZ = -d / 2 + 0.78;
    const bossGeo = cachedGeometry('pot-boss', ()=>new THREE.CylinderGeometry(0.5, 0.54, 0.16, 20));
    const boss = new THREE.Mesh(bossGeo, bodyBlue);
    boss.position.set(screwX, topY - 0.02, screwZ);
    frameStatics.push(boss);
    const seamGeo = cachedGeometry('pot-seam', ()=>new THREE.TorusGeometry(0.62, 0.018, 6, 36));
    const seamMat = plastic(0x2c4a79, 0.66);
    const seam = new THREE.Mesh(seamGeo, seamMat);
    seam.rotation.x = -Math.PI / 2;
    seam.position.set(screwX, topY + 0.008, screwZ);
    frameStatics.push(seam);
    const partGeo = cachedGeometry(`pot-part:${w.toFixed(2)}:${d.toFixed(2)}`, ()=>new THREE.BoxGeometry(w + 0.012, 0.018, d + 0.012));
    const parting = new THREE.Mesh(partGeo, seamMat);
    parting.position.y = baseY + h * 0.42;
    frameStatics.push(parting);
    for (const m of mergeStatic(frameStatics))frame.add(m);
    const screw = new THREE.Group();
    screw.position.set(screwX, topY - 0.06, screwZ);
    const head = new THREE.Mesh(knurledScrewGeometry(), brass());
    screw.add(head);
    const slotFloorGeo = cachedGeometry('pot-slot-floor', ()=>new THREE.BoxGeometry(0.6, 0.06, 0.15));
    const slotFloor = new THREE.Mesh(slotFloorGeo, cachedMaterial('pot-slot-mat', ()=>new THREE.MeshStandardMaterial({
            color: 0x2e2618,
            roughness: 0.55,
            metalness: 0.5
        })));
    slotFloor.position.y = 0.08;
    screw.add(slotFloor);
    frame.add(screw);
    const rOhm = Number(paramOf(comp.params, entry, 'resistance') ?? 10000);
    const exp = Math.max(0, Math.floor(Math.log10(Math.max(1, rOhm))) - 1);
    const code = `${Math.round(rOhm / 10 ** exp)}${exp}`;
    const lx = (screwX + 0.95 + w / 2) / 2;
    const ink = (text, texW, texH)=>{
        const tex = textTexture(text, {
            w: texW,
            h: texH,
            fg: '#d9dce1'
        });
        if (!tex) return null;
        return cachedMaterial(`pot-ink:${text}|${texW}x${texH}`, ()=>{
            const m = new THREE.MeshStandardMaterial({
                map: tex,
                transparent: true,
                depthWrite: false,
                roughness: 0.6,
                metalness: 0
            });
            m.bumpMap = tex;
            m.bumpScale = 0.35;
            return m;
        });
    };
    const legend = (text, lw, lh, z, texW, texH)=>{
        const mat = ink(text, texW, texH);
        if (!mat) return;
        const geo = cachedGeometry(`toplabel:${lw.toFixed(2)}x${lh.toFixed(2)}`, ()=>{
            const g = new THREE.PlaneGeometry(lw, lh);
            g.rotateX(-Math.PI / 2);
            return g;
        });
        const lbl = new THREE.Mesh(geo, mat);
        lbl.position.set(lx, topY + 0.006, z);
        frame.add(lbl);
    };
    legend('BOURNS', 1.5, 0.44, -d * 0.18, 256, 72);
    legend(`3296  ${code}`, 1.8, 0.42, d * 0.18, 256, 64);
    group.add(frame);
    const legInsetX = w / 2 - 0.35;
    const legInsetZ = d / 2 - 0.35;
    const runY = 0.1;
    const legStatics = [];
    for (const p of pins){
        const rel = p.clone().sub(c);
        const relX = rel.dot(f.dir);
        const relZ = rel.dot(f.perp);
        if (Math.abs(relX) <= legInsetX && Math.abs(relZ) <= legInsetZ) {
            legStatics.push(pinLeg(p, baseY + 0.2, 0.055));
            continue;
        }
        const inX = THREE.MathUtils.clamp(relX, -legInsetX, legInsetX);
        const inZ = THREE.MathUtils.clamp(relZ, -legInsetZ, legInsetZ);
        const entryPt = c.clone().addScaledVector(f.dir, inX).addScaledVector(f.perp, inZ);
        legStatics.push(legMesh(fromHole(p, new THREE.Vector3(p.x, runY, p.z), new THREE.Vector3(entryPt.x, runY, entryPt.z), new THREE.Vector3(entryPt.x, baseY + 0.3, entryPt.z)), 0.055));
    }
    for (const m of mergeStatic(legStatics))group.add(m);
    const applyKnob = (pos)=>{
        screw.rotation.y = -THREE.MathUtils.clamp(pos, 0, 1) * Math.PI * 2 * 6.5;
    };
    applyKnob(Number(paramOf(comp.params, entry, 'position') ?? 0.5));
    return {
        object: group,
        pinWorld: pins.map((p)=>p.clone()),
        update: (c2, e2)=>{
            applyKnob(Number(paramOf(c2.params, e2, 'position') ?? 0.5));
        }
    };
}
function buildPhotoresistor(_comp, _entry, pins, routed) {
    const group = new THREE.Group();
    const [a, b] = [
        pins[0],
        pins[1]
    ];
    const f = frameBetween(a, b);
    const rp = routedPoseFor(routed, pins, 2);
    const R = 0.55;
    const body = new THREE.Group();
    const cy = 0.62;
    if (rp) body.position.set(rp.center.x, Math.max(0, rp.center.y - cy), rp.center.z);
    else body.position.set(f.mid.x, 0, f.mid.z);
    body.rotation.y = rp ? yawOf(rp.dir, f.angleY) : f.angleY;
    const coat = plastic(0xc77e35, 0.5);
    coat.side = THREE.DoubleSide;
    const coatStatics = [];
    const ringGeo = cachedGeometry('ldr-ring', ()=>new THREE.CylinderGeometry(0.56, 0.56, 0.44, 24, 1, true));
    const ring = new THREE.Mesh(ringGeo, coat);
    ring.position.y = 0.66;
    coatStatics.push(ring);
    const rimGeo = cachedGeometry('ldr-rim', ()=>new THREE.TorusGeometry(0.535, 0.04, 6, 24));
    const rim = new THREE.Mesh(rimGeo, coat);
    rim.rotation.x = -Math.PI / 2;
    rim.position.y = 0.88;
    coatStatics.push(rim);
    const baseGeo = cachedGeometry('ldr-base', ()=>new THREE.CylinderGeometry(0.56, 0.56, 0.08, 24));
    const base = new THREE.Mesh(baseGeo, coat);
    base.position.y = 0.46;
    coatStatics.push(base);
    for (const m of mergeStatic(coatStatics))body.add(m);
    const substrate = cachedMaterial('ldr-substrate', ()=>new THREE.MeshPhysicalMaterial({
            color: 0xcfc3a4,
            roughness: 0.55,
            metalness: 0
        }));
    const subGeo = cachedGeometry('ldr-substrate-geo', ()=>new THREE.CylinderGeometry(0.53, 0.53, 0.18, 24));
    const sub = new THREE.Mesh(subGeo, substrate);
    sub.position.y = cy + 0.08;
    body.add(sub);
    const trackGeo = cachedGeometry('ldr-track', ()=>{
        const rows = 6;
        const halfZ = 0.33;
        const pts = [];
        for(let i = 0; i <= rows; i++){
            const z = -halfZ + 2 * halfZ * i / rows;
            const xr = Math.sqrt(Math.max(0.03, 0.47 * 0.47 - z * z)) * 0.94;
            const s = i % 2 === 0 ? 1 : -1;
            pts.push(new THREE.Vector3(-s * xr, 0, z));
            pts.push(new THREE.Vector3(s * xr, 0, z));
        }
        const path = roundedPath(pts, 0.07);
        return new THREE.TubeGeometry(path, 96, 0.034, 6, false);
    });
    const trackMat = cachedMaterial('ldr-track-mat', ()=>new THREE.MeshPhysicalMaterial({
            color: 0xc05a20,
            roughness: 0.38,
            metalness: 0,
            clearcoat: 0.4,
            clearcoatRoughness: 0.25
        }));
    const track = new THREE.Mesh(trackGeo, trackMat);
    track.position.y = cy + 0.175;
    body.add(track);
    const windowGeo = cachedGeometry('ldr-window', ()=>new THREE.CylinderGeometry(0.52, 0.52, 0.05, 24));
    const windowMat = cachedMaterial('ldr-window-mat', ()=>new THREE.MeshPhysicalMaterial({
            color: 0xf2f4f6,
            roughness: 0.08,
            metalness: 0,
            clearcoat: 0.5,
            clearcoatRoughness: 0.12,
            envMapIntensity: 0.6,
            transparent: true,
            opacity: 0.15,
            depthWrite: true
        }));
    const win = new THREE.Mesh(windowGeo, windowMat);
    win.position.y = 0.85;
    body.add(win);
    group.add(body);
    const interior = new THREE.Vector3();
    const statics = [];
    if (rp) {
        for (const leg of rp.legs){
            const path = leg.slice();
            interior.set(body.position.x, body.position.y + cy, body.position.z);
            extendIntoBody(path, interior, null, 0.2);
            statics.push(legMesh(path));
        }
    } else {
        const inset = Math.min(0.22, Math.max(0.1, f.dist * 0.22));
        for (const [pin, sideSign] of [
            [
                a,
                -1
            ],
            [
                b,
                1
            ]
        ]){
            const entryPt = f.mid.clone().addScaledVector(f.dir, sideSign * inset).setY(cy - 0.05);
            statics.push(legMesh(fromHole(pin, new THREE.Vector3(pin.x, 0.3, pin.z), entryPt)));
        }
    }
    for (const m of mergeStatic(statics))group.add(m);
    return {
        object: group,
        pinWorld: pins.map((p)=>p.clone())
    };
}

return {resistorBandColors,resistorProfile,resistorRadiusAt,resistorBandLayout,buildResistor,buildDiode,buildCapacitor,buildInductor,buildPotentiometer,buildPhotoresistor}})();
const $22=(()=>{
const {paramOf}=$1;
const {BuildResult,cachedGeometry,cachedMaterial,centroidOf,extendIntoBody,fakeLotCode,frameBetween,fromHole,labelMaterial,legMesh,markShared,mergeStatic,noiseNormalTexture,routedPoseFor,shortLabel,yawOf}=$18;
const LED_COLORS = {
    red: 0xff3526,
    green: 0x2ecc55,
    yellow: 0xffd02e,
    blue: 0x2e66ff,
    white: 0xf2f2f2
};
const LED_WATER_CLEAR = new Set([
    'blue',
    'white'
]);
const LED_GLASS_DIFFUSED = {
    roughness: 0.32,
    transmission: 0.55
};
const LED_GLASS_CLEAR = {
    color: 0xf2f5f8,
    roughness: 0.03,
    transmission: 1.0
};
const LED_GLASS_BURNED = {
    color: 0x33322e,
    roughness: 0.45
};
const LED_BASE_Y = 0.49;
const LED_CYL_H = 0.98;
const LED_DOME_R = 0.42;
const LED_FLANGE_R = 0.5;
const LED_FLAT_X = 0.38;
const LED_ROUTED_LIFT = 0.9;
let glowTex;
function ledGlowTexture() {
    if (glowTex !== undefined) return glowTex;
    if (typeof document === 'undefined') return glowTex = null;
    const S = 128;
    const canvas = document.createElement('canvas');
    canvas.width = S;
    canvas.height = S;
    const ctx = canvas.getContext('2d');
    if (!ctx) return glowTex = null;
    const g = ctx.createRadialGradient(S / 2, S / 2, 0, S / 2, S / 2, S / 2);
    g.addColorStop(0, 'rgba(255,255,255,0.9)');
    g.addColorStop(0.2, 'rgba(255,255,255,0.5)');
    g.addColorStop(0.55, 'rgba(255,255,255,0.14)');
    g.addColorStop(1, 'rgba(255,255,255,0)');
    ctx.fillStyle = g;
    ctx.fillRect(0, 0, S, S);
    const tex = new THREE.CanvasTexture(canvas);
    markShared(tex);
    glowTex = tex;
    return tex;
}
function ledFlangeGeometry() {
    return cachedGeometry('led-flange', ()=>{
        const R = LED_FLANGE_R;
        const theta = Math.acos(LED_FLAT_X / R);
        const shape = new THREE.Shape();
        shape.moveTo(LED_FLAT_X, -Math.sin(theta) * R);
        shape.absarc(0, 0, R, -theta, theta - Math.PI * 2, true);
        shape.closePath();
        const g = new THREE.ExtrudeGeometry(shape, {
            depth: 0.12,
            bevelEnabled: false,
            curveSegments: 22
        });
        g.rotateX(-Math.PI / 2);
        return g;
    });
}
function buildLed(comp, entry, pins, routed) {
    const group = new THREE.Group();
    const [a, k] = [
        pins[0],
        pins[1]
    ];
    const f = frameBetween(a, k);
    const rp = routedPoseFor(routed, pins, 2);
    const colorName = String(paramOf(comp.params, entry, 'color') ?? 'red');
    const color = LED_COLORS[colorName] ?? LED_COLORS.red;
    const waterClear = LED_WATER_CLEAR.has(colorName);
    const tint = new THREE.Color(color).lerp(new THREE.Color(0xffffff), 0.05);
    const baseY = LED_BASE_Y;
    const cylH = LED_CYL_H;
    const domeR = LED_DOME_R;
    const domeY = baseY + cylH;
    const glass = waterClear ? new THREE.MeshPhysicalMaterial({
        color: LED_GLASS_CLEAR.color,
        roughness: LED_GLASS_CLEAR.roughness,
        metalness: 0,
        ior: 1.5,
        transmission: LED_GLASS_CLEAR.transmission,
        thickness: 0.45,
        specularIntensity: 1.0,
        emissive: new THREE.Color(color),
        emissiveIntensity: 0
    }) : new THREE.MeshPhysicalMaterial({
        color: tint,
        roughness: LED_GLASS_DIFFUSED.roughness,
        metalness: 0,
        ior: 1.5,
        transmission: LED_GLASS_DIFFUSED.transmission,
        thickness: 0.6,
        attenuationColor: new THREE.Color(color),
        attenuationDistance: 1.0,
        specularIntensity: 1.0,
        clearcoat: 0.55,
        clearcoatRoughness: 0.18,
        emissive: new THREE.Color(color),
        emissiveIntensity: 0
    });
    const bodyGroup = new THREE.Group();
    if (rp) {
        const yOff = Math.max(-0.45, rp.center.y - LED_ROUTED_LIFT);
        bodyGroup.position.set(rp.center.x, yOff, rp.center.z);
        bodyGroup.rotation.y = yawOf(rp.dir, f.angleY);
    } else {
        bodyGroup.position.set(f.mid.x, 0, f.mid.z);
        bodyGroup.rotation.y = f.angleY;
    }
    const cylGeo = cachedGeometry('led-cyl', ()=>new THREE.CylinderGeometry(domeR, domeR, cylH, 24));
    const cyl = new THREE.Mesh(cylGeo, glass);
    cyl.position.y = baseY + cylH / 2;
    const domeGeo = cachedGeometry('led-dome', ()=>new THREE.SphereGeometry(domeR, 24, 12, 0, Math.PI * 2, 0, Math.PI / 2));
    const dome = new THREE.Mesh(domeGeo, glass);
    dome.position.y = domeY;
    for (const m of mergeStatic([
        cyl,
        dome
    ]))bodyGroup.add(m);
    const flange = new THREE.Mesh(ledFlangeGeometry(), glass);
    flange.position.y = baseY - 0.02;
    bodyGroup.add(flange);
    const frameMetal = cachedMaterial('led-frame', ()=>new THREE.MeshPhysicalMaterial({
            color: 0x8d9298,
            metalness: 1.0,
            roughness: 0.35
        }));
    const anvilGeo = cachedGeometry('led-anvil', ()=>new THREE.BoxGeometry(0.16, 0.56, 0.22));
    const anvil = new THREE.Mesh(anvilGeo, frameMetal);
    anvil.position.set(0.13, baseY + 0.28, 0);
    const postGeo = cachedGeometry('led-post', ()=>new THREE.BoxGeometry(0.09, 0.42, 0.12));
    const post = new THREE.Mesh(postGeo, frameMetal);
    post.position.set(-0.14, baseY + 0.21, 0);
    for (const m of mergeStatic([
        anvil,
        post
    ]))bodyGroup.add(m);
    const cupGeo = cachedGeometry('led-cup', ()=>new THREE.CylinderGeometry(0.24, 0.12, 0.17, 16, 1, true));
    const cupMat = cachedMaterial('led-cup-mat', ()=>new THREE.MeshPhysicalMaterial({
            color: 0xc8ccd0,
            metalness: 1.0,
            roughness: 0.25,
            side: THREE.DoubleSide
        }));
    const cup = new THREE.Mesh(cupGeo, cupMat);
    cup.position.set(0.13, baseY + 0.61, 0);
    bodyGroup.add(cup);
    const dieMat = new THREE.MeshStandardMaterial({
        color: 0x6a665a,
        roughness: 0.4,
        emissive: color,
        emissiveIntensity: 0
    });
    const dieGeo = cachedGeometry('led-die', ()=>new THREE.BoxGeometry(0.09, 0.05, 0.09));
    const die = new THREE.Mesh(dieGeo, dieMat);
    die.position.set(0.13, baseY + 0.58, 0);
    bodyGroup.add(die);
    const bondGeo = cachedGeometry('led-bond', ()=>{
        const curve = new THREE.QuadraticBezierCurve3(new THREE.Vector3(-0.14, 0.43, 0), new THREE.Vector3(0.0, 0.8, 0.02), new THREE.Vector3(0.12, 0.61, 0));
        return new THREE.TubeGeometry(curve, 12, 0.014, 5, false);
    });
    const gold = cachedMaterial('led-bond-mat', ()=>new THREE.MeshPhysicalMaterial({
            color: 0xd6b25e,
            metalness: 1.0,
            roughness: 0.28
        }));
    const bond = new THREE.Mesh(bondGeo, gold);
    bond.position.y = baseY;
    bodyGroup.add(bond);
    group.add(bodyGroup);
    const flangeBottomY = bodyGroup.position.y + baseY - 0.02;
    const underY = Math.max(0.14, flangeBottomY - 0.14);
    const axisX = Math.cos(bodyGroup.rotation.y);
    const axisZ = -Math.sin(bodyGroup.rotation.y);
    const bottomEntry = (side)=>new THREE.Vector3(bodyGroup.position.x + axisX * side * 0.25, flangeBottomY + 0.3, bodyGroup.position.z + axisZ * side * 0.25);
    const legStatics = [];
    if (rp) {
        const exitR = LED_FLANGE_R + 0.18;
        rp.legs.forEach((leg, i)=>{
            const path = [];
            for (const p of leg){
                if (path.length > 0 && Math.hypot(p.x - bodyGroup.position.x, p.z - bodyGroup.position.z) < exitR) {
                    break;
                }
                path.push(new THREE.Vector3(p.x, Math.min(p.y, underY), p.z));
            }
            const last = path[path.length - 1];
            if (Math.abs(last.y - underY) > 0.04) path.push(new THREE.Vector3(last.x, underY, last.z));
            const entryPt = bottomEntry(i === 0 ? -1 : 1);
            if (Math.hypot(last.x - entryPt.x, last.z - entryPt.z) > 1e-3) {
                path.push(new THREE.Vector3(entryPt.x, underY, entryPt.z));
            }
            path.push(entryPt);
            legStatics.push(legMesh(path, 0.055));
        });
    } else {
        for (const [pin, side] of [
            [
                a,
                -1
            ],
            [
                k,
                1
            ]
        ]){
            const entryPt = bottomEntry(side);
            legStatics.push(legMesh(fromHole(pin, new THREE.Vector3(pin.x, underY, pin.z), new THREE.Vector3(entryPt.x, underY, entryPt.z), entryPt), 0.055));
        }
    }
    for (const m of mergeStatic(legStatics))group.add(m);
    const glowMat = new THREE.SpriteMaterial({
        map: ledGlowTexture(),
        color,
        transparent: true,
        opacity: 0,
        depthWrite: false,
        blending: THREE.AdditiveBlending
    });
    const glow = new THREE.Sprite(glowMat);
    glow.position.set(bodyGroup.position.x, bodyGroup.position.y + domeY + 0.15, bodyGroup.position.z);
    glow.scale.setScalar(2.2);
    glow.visible = false;
    group.add(glow);
    const state = {
        burned: false
    };
    const restoreLive = ()=>{
        if (waterClear) {
            glass.color.setHex(LED_GLASS_CLEAR.color);
            glass.roughness = LED_GLASS_CLEAR.roughness;
            glass.transmission = LED_GLASS_CLEAR.transmission;
        } else {
            glass.color.copy(tint);
            glass.roughness = LED_GLASS_DIFFUSED.roughness;
            glass.transmission = LED_GLASS_DIFFUSED.transmission;
        }
    };
    const update = (_c2, _e2, telemetry)=>{
        if (telemetry?.burned) {
            if (!state.burned) {
                state.burned = true;
                glass.color.setHex(LED_GLASS_BURNED.color);
                glass.roughness = LED_GLASS_BURNED.roughness;
                glass.transmission = waterClear ? 0.12 : 0.05;
                glass.emissiveIntensity = 0;
                dieMat.emissiveIntensity = 0;
                dieMat.color.setHex(0x191813);
                glow.visible = false;
                glowMat.opacity = 0;
            }
            return;
        }
        if (state.burned) {
            state.burned = false;
            restoreLive();
            dieMat.color.setHex(0x6a665a);
        }
        const b = THREE.MathUtils.clamp(telemetry?.ledBrightness ?? 0, 0, 1);
        dieMat.emissiveIntensity = b <= 0.001 ? 0 : 0.4 + 5.5 * b;
        glass.emissiveIntensity = b <= 0.001 ? 0 : waterClear ? 0.12 + 0.5 * b : 0.25 + 0.9 * b;
        if (b > 0.05) {
            glow.visible = true;
            glowMat.opacity = Math.min(1, 0.3 + 0.7 * b);
            glow.scale.setScalar(2.0 + 1.4 * b);
        } else {
            glow.visible = false;
            glowMat.opacity = 0;
        }
    };
    return {
        object: group,
        pinWorld: pins.map((p)=>p.clone()),
        update
    };
}
const TO92_R = 0.85;
const TO92_CHORD = 0.51;
const TO92_H = 1.42;
const TO92_BASE_Y = 0.4;
const TO92_FACE_Z = 0.68;
function to92Mold() {
    return cachedMaterial('to92-mold', ()=>{
        const m = new THREE.MeshPhysicalMaterial({
            color: 0x232326,
            roughness: 0.62,
            metalness: 0,
            clearcoat: 0.06,
            clearcoatRoughness: 0.5
        });
        const n = noiseNormalTexture();
        if (n) {
            m.normalMap = n;
            m.normalScale.set(0.45, 0.45);
        }
        return m;
    });
}
function to92BodyGeometry() {
    return cachedGeometry('to92-body', ()=>{
        const R = TO92_R;
        const c = TO92_CHORD;
        const aHalf = Math.sqrt(R * R - c * c);
        const t1 = Math.atan2(-c, -aHalf);
        const t2 = Math.atan2(-c, aHalf);
        const shape = new THREE.Shape();
        shape.moveTo(-aHalf, 0);
        shape.absarc(0, c, R, t1, t2, true);
        shape.closePath();
        const g = new THREE.ExtrudeGeometry(shape, {
            depth: TO92_H - 0.1,
            curveSegments: 24,
            bevelEnabled: true,
            bevelThickness: 0.05,
            bevelSize: 0.05,
            bevelSegments: 2
        });
        g.rotateX(-Math.PI / 2);
        g.translate(0, TO92_BASE_Y + 0.05, TO92_FACE_Z);
        return g;
    });
}
function buildTo92(_comp, entry, pins, routed) {
    const group = new THREE.Group();
    const c = centroidOf(pins);
    const f = frameBetween(pins[0], pins[pins.length - 1]);
    const rp = routedPoseFor(routed, pins, Math.min(3, pins.length));
    const baseY = TO92_BASE_Y;
    const bodyH = TO92_H;
    const faceZ = TO92_FACE_Z;
    const frame = new THREE.Group();
    if (rp) {
        frame.position.set(rp.center.x, 0, rp.center.z);
        frame.rotation.y = yawOf(rp.dir, f.angleY);
    } else {
        frame.position.set(c.x, 0, c.z);
        frame.rotation.y = f.angleY;
    }
    frame.add(new THREE.Mesh(to92BodyGeometry(), to92Mold()));
    const code = shortLabel(entry);
    const lblMat = labelMaterial(code, {
        w: 256,
        h: 80,
        fg: '#d6d6d8'
    });
    if (lblMat) {
        const lblGeo = cachedGeometry('to92-label', ()=>new THREE.PlaneGeometry(1.0, 0.36));
        const lbl = new THREE.Mesh(lblGeo, lblMat);
        lbl.position.set(0, baseY + bodyH * 0.62, faceZ + 0.075);
        frame.add(lbl);
    }
    const lotMat = labelMaterial(fakeLotCode(code), {
        w: 256,
        h: 72,
        fg: '#9b9b9e'
    });
    if (lotMat) {
        const lotGeo = cachedGeometry('to92-lot', ()=>new THREE.PlaneGeometry(0.72, 0.22));
        const lot = new THREE.Mesh(lotGeo, lotMat);
        lot.position.set(0, baseY + bodyH * 0.34, faceZ + 0.075);
        frame.add(lot);
    }
    group.add(frame);
    const statics = [];
    if (rp) {
        const interior = new THREE.Vector3(frame.position.x, baseY + 0.45, frame.position.z);
        for (const leg of rp.legs){
            const path = leg.slice();
            extendIntoBody(path, interior, null, 0.2);
            statics.push(legMesh(path));
        }
    } else {
        const n = pins.length;
        for(let i = 0; i < n; i++){
            const pin = pins[i];
            const lx = (i - (n - 1) / 2) * 0.5;
            const entryPt = c.clone().addScaledVector(f.dir, lx).addScaledVector(f.perp, -0.15);
            statics.push(legMesh(fromHole(pin, new THREE.Vector3(pin.x, 0.3, pin.z), new THREE.Vector3(entryPt.x, baseY - 0.1, entryPt.z), new THREE.Vector3(entryPt.x, baseY + 0.25, entryPt.z))));
        }
    }
    for (const m of mergeStatic(statics))group.add(m);
    return {
        object: group,
        pinWorld: pins.map((p)=>p.clone())
    };
}

return {buildLed,buildTo92}})();
const $24=(()=>{
const {BoxGeometry,Vector3}=THREE;
const _tempNormal = new Vector3();
function getUv( faceDirVector, normal, uvAxis, projectionAxis, radius, sideLength ) {
	const totArcLength = 2 * Math.PI * radius / 4;
	const centerLength = Math.max( sideLength - 2 * radius, 0 );
	const halfArc = Math.PI / 4;
	_tempNormal.copy( normal );
	_tempNormal[ projectionAxis ] = 0;
	_tempNormal.normalize();
	const arcUvRatio = 0.5 * totArcLength / ( totArcLength + centerLength );
	const arcAngleRatio = 1.0 - ( _tempNormal.angleTo( faceDirVector ) / halfArc );
	if ( Math.sign( _tempNormal[ uvAxis ] ) === 1 ) {
		return arcAngleRatio * arcUvRatio;
	} else {
		const lenUv = centerLength / ( totArcLength + centerLength );
		return lenUv + arcUvRatio + arcUvRatio * ( 1.0 - arcAngleRatio );
	}
}
class RoundedBoxGeometry extends BoxGeometry {
	constructor( width = 1, height = 1, depth = 1, segments = 2, radius = 0.1 ) {
		segments = segments * 2 + 1;
		radius = Math.min( width / 2, height / 2, depth / 2, radius );
		super( 1, 1, 1, segments, segments, segments );
		if ( segments === 1 ) return;
		const geometry2 = this.toNonIndexed();
		this.index = null;
		this.attributes.position = geometry2.attributes.position;
		this.attributes.normal = geometry2.attributes.normal;
		this.attributes.uv = geometry2.attributes.uv;
		const position = new Vector3();
		const normal = new Vector3();
		const box = new Vector3( width, height, depth ).divideScalar( 2 ).subScalar( radius );
		const positions = this.attributes.position.array;
		const normals = this.attributes.normal.array;
		const uvs = this.attributes.uv.array;
		const faceTris = positions.length / 6;
		const faceDirVector = new Vector3();
		const halfSegmentSize = 0.5 / segments;
		for ( let i = 0, j = 0; i < positions.length; i += 3, j += 2 ) {
			position.fromArray( positions, i );
			normal.copy( position );
			normal.x -= Math.sign( normal.x ) * halfSegmentSize;
			normal.y -= Math.sign( normal.y ) * halfSegmentSize;
			normal.z -= Math.sign( normal.z ) * halfSegmentSize;
			normal.normalize();
			positions[ i + 0 ] = box.x * Math.sign( position.x ) + normal.x * radius;
			positions[ i + 1 ] = box.y * Math.sign( position.y ) + normal.y * radius;
			positions[ i + 2 ] = box.z * Math.sign( position.z ) + normal.z * radius;
			normals[ i + 0 ] = normal.x;
			normals[ i + 1 ] = normal.y;
			normals[ i + 2 ] = normal.z;
			const side = Math.floor( i / faceTris );
			switch ( side ) {
				case 0: // right
					faceDirVector.set( 1, 0, 0 );
					uvs[ j + 0 ] = getUv( faceDirVector, normal, 'z', 'y', radius, depth );
					uvs[ j + 1 ] = 1.0 - getUv( faceDirVector, normal, 'y', 'z', radius, height );
					break;
				case 1: // left
					faceDirVector.set( - 1, 0, 0 );
					uvs[ j + 0 ] = 1.0 - getUv( faceDirVector, normal, 'z', 'y', radius, depth );
					uvs[ j + 1 ] = 1.0 - getUv( faceDirVector, normal, 'y', 'z', radius, height );
					break;
				case 2: // top
					faceDirVector.set( 0, 1, 0 );
					uvs[ j + 0 ] = 1.0 - getUv( faceDirVector, normal, 'x', 'z', radius, width );
					uvs[ j + 1 ] = getUv( faceDirVector, normal, 'z', 'x', radius, depth );
					break;
				case 3: // bottom
					faceDirVector.set( 0, - 1, 0 );
					uvs[ j + 0 ] = 1.0 - getUv( faceDirVector, normal, 'x', 'z', radius, width );
					uvs[ j + 1 ] = 1.0 - getUv( faceDirVector, normal, 'z', 'x', radius, depth );
					break;
				case 4: // front
					faceDirVector.set( 0, 0, 1 );
					uvs[ j + 0 ] = 1.0 - getUv( faceDirVector, normal, 'x', 'y', radius, width );
					uvs[ j + 1 ] = 1.0 - getUv( faceDirVector, normal, 'y', 'x', radius, height );
					break;
				case 5: // back
					faceDirVector.set( 0, 0, - 1 );
					uvs[ j + 0 ] = getUv( faceDirVector, normal, 'x', 'y', radius, width );
					uvs[ j + 1 ] = 1.0 - getUv( faceDirVector, normal, 'y', 'x', radius, height );
					break;
			}
		}
	}
}

return {RoundedBoxGeometry}})();
const $25=(()=>{
const {BuildResult,cachedGeometry,cachedMaterial,centroidOf,etchedLabelMaterial,fakeLotCode,gullWingLeg,mergeStatic,moldedEpoxy,pinLeg,shortLabel}=$18;
function dipExtents(pins) {
    let minX = Infinity;
    let maxX = -Infinity;
    for (const p of pins){
        minX = Math.min(minX, p.x);
        maxX = Math.max(maxX, p.x);
    }
    if (!Number.isFinite(minX)) {
        minX = 0;
        maxX = 0;
    }
    const c = centroidOf(pins);
    return {
        minX,
        maxX,
        cx: (minX + maxX) / 2,
        zc: pins.length ? c.z : 8,
        span: maxX - minX
    };
}
function draftBodyGeometry(w, h, d, inset = 0.09) {
    const key = `draft-body:${w.toFixed(2)}:${h.toFixed(2)}:${d.toFixed(2)}:${inset.toFixed(2)}`;
    return cachedGeometry(key, ()=>{
        const zi = d / 2 - inset;
        const zo = d / 2;
        const s = new THREE.Shape();
        s.moveTo(-zi, 0);
        s.lineTo(-zo, h * 0.5);
        s.lineTo(-zi, h);
        s.lineTo(zi, h);
        s.lineTo(zo, h * 0.5);
        s.lineTo(zi, 0);
        s.closePath();
        const ext = new THREE.ExtrudeGeometry(s, {
            depth: w,
            bevelEnabled: false,
            curveSegments: 2
        });
        ext.rotateY(Math.PI / 2);
        ext.translate(-w / 2, 0, 0);
        const plain = new THREE.BufferGeometry();
        plain.copy(ext);
        return plain;
    });
}
function buildDip(_comp, entry, pins) {
    const group = new THREE.Group();
    const { minX, maxX, cx, zc, span } = dipExtents(pins);
    const bodyW = span + 1.5;
    const bodyD = 2.45;
    const bodyH = 0.62;
    const baseY = 0.32;
    const topY = baseY + bodyH;
    const pin1 = pins[0];
    const endSign = pin1 && pin1.x > cx ? 1 : -1;
    const flipped = endSign > 0;
    const body = new THREE.Mesh(draftBodyGeometry(bodyW, bodyH, bodyD, 0.09), moldedEpoxy(0x1a1a1c, 0.45));
    body.position.set(cx, baseY, zc);
    group.add(body);
    const recess = cachedMaterial('dip-recess', ()=>new THREE.MeshPhysicalMaterial({
            color: 0x0a0a0c,
            roughness: 0.7,
            metalness: 0
        }));
    const ejector = cachedMaterial('dip-ejector', ()=>new THREE.MeshPhysicalMaterial({
            color: 0x141416,
            roughness: 0.22,
            metalness: 0
        }));
    const rim = cachedMaterial('dip-rim', ()=>new THREE.MeshPhysicalMaterial({
            color: 0x2e2e32,
            roughness: 0.35,
            metalness: 0
        }));
    const statics = [];
    const notchSideGeo = cachedGeometry('dip-notch-side', ()=>new THREE.CylinderGeometry(0.22, 0.22, 0.4, 12));
    const notchSide = new THREE.Mesh(notchSideGeo, recess);
    notchSide.position.set(cx + endSign * (bodyW / 2), baseY + bodyH / 2, zc);
    statics.push(notchSide);
    const notchTopGeo = cachedGeometry('dip-notch', ()=>new THREE.CylinderGeometry(0.24, 0.24, 0.03, 16));
    const notchTop = new THREE.Mesh(notchTopGeo, recess);
    notchTop.position.set(cx + endSign * (bodyW / 2 - 0.1), topY + 0.006, zc);
    statics.push(notchTop);
    const notchRimGeo = cachedGeometry('dip-notch-rim', ()=>{
        const g = new THREE.RingGeometry(0.24, 0.29, 16);
        g.rotateX(-Math.PI / 2);
        return g;
    });
    const notchRim = new THREE.Mesh(notchRimGeo, rim);
    notchRim.position.set(cx + endSign * (bodyW / 2 - 0.1), topY + 0.004, zc);
    statics.push(notchRim);
    if (pin1) {
        const dz = pin1.z > zc ? bodyD / 2 - 0.42 : -(bodyD / 2 - 0.42);
        const dx = flipped ? maxX - 0.18 : minX + 0.18;
        const dimpleGeo = cachedGeometry('dip-dimple', ()=>new THREE.CylinderGeometry(0.1, 0.1, 0.025, 12));
        const dimple = new THREE.Mesh(dimpleGeo, recess);
        dimple.position.set(dx, topY + 0.006, zc + dz);
        statics.push(dimple);
        const dotRimGeo = cachedGeometry('dip-dimple-rim', ()=>{
            const g = new THREE.RingGeometry(0.1, 0.14, 12);
            g.rotateX(-Math.PI / 2);
            return g;
        });
        const dotRim = new THREE.Mesh(dotRimGeo, rim);
        dotRim.position.set(dx, topY + 0.004, zc + dz);
        statics.push(dotRim);
    }
    const ejectorGeo = cachedGeometry('dip-ejector-disc', ()=>{
        const g = new THREE.CircleGeometry(0.16, 16);
        g.rotateX(-Math.PI / 2);
        return g;
    });
    for (const [sx, sz] of [
        [
            -1,
            1
        ],
        [
            1,
            -1
        ]
    ]){
        const mark = new THREE.Mesh(ejectorGeo, ejector);
        mark.position.set(cx + sx * (bodyW / 2 - 0.62), topY + 0.005, zc + sz * 0.42);
        statics.push(mark);
    }
    for (const p of pins){
        const reach = Math.abs(p.z - zc) - bodyD / 2;
        statics.push(gullWingLeg(p, zc, {
            enterY: baseY + bodyH * 0.4,
            reach,
            width: 0.34
        }));
    }
    for (const m of mergeStatic(statics))group.add(m);
    const code = shortLabel(entry);
    const lblW = Math.min(Math.max(bodyW - 1.4, 1.2), 3.4);
    const lblH = lblW / 2.6;
    const lblMat = etchedLabelMaterial([
        code,
        fakeLotCode(code)
    ], lblW / lblH);
    if (lblMat) {
        const lblGeo = cachedGeometry(`etchlabel:${lblW.toFixed(2)}x${lblH.toFixed(2)}`, ()=>{
            const g = new THREE.PlaneGeometry(lblW, lblH);
            g.rotateX(-Math.PI / 2);
            return g;
        });
        const lbl = new THREE.Mesh(lblGeo, lblMat);
        lbl.position.set(cx - endSign * 0.2, topY + 0.02, zc);
        if (flipped) lbl.rotation.y = Math.PI;
        group.add(lbl);
    }
    return {
        object: group,
        pinWorld: pins.map((p)=>p.clone())
    };
}
const SEG_UNLIT = {
    color: 0x240808,
    emissive: 0x550000,
    intensity: 0.25
};
const SEG_LIT = {
    color: 0x7a1410,
    emissive: 0xff3020,
    intensity: 1.4
};
const SEG_LAYOUT = [
    {
        name: 'a',
        x: 0,
        z: -1.05,
        kind: 'h'
    },
    {
        name: 'g',
        x: 0,
        z: 0,
        kind: 'h'
    },
    {
        name: 'd',
        x: 0,
        z: 1.05,
        kind: 'h'
    },
    {
        name: 'f',
        x: -0.62,
        z: -0.52,
        kind: 'v'
    },
    {
        name: 'b',
        x: 0.62,
        z: -0.52,
        kind: 'v'
    },
    {
        name: 'e',
        x: -0.62,
        z: 0.52,
        kind: 'v'
    },
    {
        name: 'c',
        x: 0.62,
        z: 0.52,
        kind: 'v'
    },
    {
        name: 'dp',
        x: 1.1,
        z: 1.05,
        kind: 'dot'
    }
];
function buildSevenSeg(_comp, _entry, pins) {
    const group = new THREE.Group();
    const { cx, zc, span } = dipExtents(pins);
    const baseY = 0.3;
    const bodyH = 0.95;
    const topY = baseY + bodyH;
    const pin1 = pins[0];
    const flipped = !!pin1 && pin1.x > cx;
    const body = new THREE.Mesh(draftBodyGeometry(span + 1.8, bodyH, 3.3, 0.08), moldedEpoxy(0x232327, 0.5));
    body.position.set(cx, baseY, zc);
    group.add(body);
    const statics = [];
    const bezelMat = cachedMaterial('7seg-bezel', ()=>new THREE.MeshPhysicalMaterial({
            color: 0x1b1b1f,
            roughness: 0.5,
            metalness: 0
        }));
    const W = span + 1.55;
    const D = 3.05;
    const bezelH = 0.16;
    const railGeo = cachedGeometry(`7seg-bzx:${W.toFixed(2)}`, ()=>new THREE.BoxGeometry(W - 0.48, bezelH, 0.24));
    const sideGeo = cachedGeometry('7seg-bzz', ()=>new THREE.BoxGeometry(0.24, bezelH, D));
    for (const sz of [
        -1,
        1
    ]){
        const rail = new THREE.Mesh(railGeo, bezelMat);
        rail.position.set(cx, topY + bezelH / 2, zc + sz * (D / 2 - 0.12));
        statics.push(rail);
    }
    for (const sx of [
        -1,
        1
    ]){
        const side = new THREE.Mesh(sideGeo, bezelMat);
        side.position.set(cx + sx * (W / 2 - 0.12), topY + bezelH / 2, zc);
        statics.push(side);
    }
    const floorMat = cachedMaterial('7seg-floor', ()=>new THREE.MeshPhysicalMaterial({
            color: 0x070709,
            roughness: 0.85,
            metalness: 0
        }));
    const floorGeo = cachedGeometry(`7seg-floor:${W.toFixed(2)}`, ()=>new THREE.BoxGeometry(W - 0.5, 0.02, D - 0.5));
    const floor = new THREE.Mesh(floorGeo, floorMat);
    floor.position.set(cx, topY + 0.012, zc);
    statics.push(floor);
    const hGeo = cachedGeometry('7seg-h', ()=>new THREE.BoxGeometry(1.0, 0.05, 0.22));
    const vGeo = cachedGeometry('7seg-v', ()=>new THREE.BoxGeometry(0.22, 0.05, 0.95));
    const dotGeo = cachedGeometry('7seg-dot', ()=>new THREE.CylinderGeometry(0.13, 0.13, 0.05, 12));
    const segMats = {};
    const segY = topY + 0.05;
    const digit = new THREE.Group();
    digit.position.set(cx, 0, zc);
    if (flipped) digit.rotation.y = Math.PI;
    for (const spec of SEG_LAYOUT){
        const mat = new THREE.MeshStandardMaterial({
            color: SEG_UNLIT.color,
            emissive: SEG_UNLIT.emissive,
            emissiveIntensity: SEG_UNLIT.intensity,
            roughness: 0.32
        });
        segMats[spec.name] = mat;
        const geo = spec.kind === 'h' ? hGeo : spec.kind === 'v' ? vGeo : dotGeo;
        const seg = new THREE.Mesh(geo, mat);
        seg.position.set(-0.15 + spec.x, segY, spec.z);
        digit.add(seg);
    }
    group.add(digit);
    const glassMat = cachedMaterial('7seg-glass', ()=>new THREE.MeshPhysicalMaterial({
            color: 0x1a070a,
            roughness: 0.08,
            metalness: 0,
            transparent: true,
            opacity: 0.45,
            depthWrite: false
        }));
    const glassGeo = cachedGeometry(`7seg-glass:${W.toFixed(2)}`, ()=>new THREE.BoxGeometry(W - 0.5, 0.03, D - 0.5));
    const glass = new THREE.Mesh(glassGeo, glassMat);
    glass.position.set(cx, topY + 0.1, zc);
    group.add(glass);
    for (const p of pins)statics.push(pinLeg(p, baseY + 0.1, 0.07));
    for (const m of mergeStatic(statics))group.add(m);
    const apply = (segments)=>{
        for (const spec of SEG_LAYOUT){
            const mat = segMats[spec.name];
            const lit = segments?.[spec.name] === true;
            const s = lit ? SEG_LIT : SEG_UNLIT;
            mat.color.setHex(s.color);
            mat.emissive.setHex(s.emissive);
            mat.emissiveIntensity = s.intensity;
        }
    };
    apply(undefined);
    return {
        object: group,
        pinWorld: pins.map((p)=>p.clone()),
        update: (_c2, _e2, telemetry)=>{
            apply(telemetry?.segments);
        }
    };
}

return {draftBodyGeometry,buildDip,buildSevenSeg}})();
const $23=(()=>{
const {RoundedBoxGeometry}=$24;
const {paramOf}=$1;
const {BuildResult,HOLE_DEPTH,cachedGeometry,cachedMaterial,centroidOf,frameBetween,gullWingLeg,markShared,mergeStatic,metal,plastic,roundedPath,topLabel}=$18;
const {draftBodyGeometry}=$25;
function roundedRectPath(w, h, r) {
    const s = new THREE.Shape();
    const x = -w / 2;
    const y = -h / 2;
    s.moveTo(x + r, y);
    s.lineTo(x + w - r, y);
    s.quadraticCurveTo(x + w, y, x + w, y + r);
    s.lineTo(x + w, y + h - r);
    s.quadraticCurveTo(x + w, y + h, x + w - r, y + h);
    s.lineTo(x + r, y + h);
    s.quadraticCurveTo(x, y + h, x, y + h - r);
    s.lineTo(x, y + r);
    s.quadraticCurveTo(x, y, x + r, y);
    return s;
}
function buildButton(comp, entry, pins) {
    const group = new THREE.Group();
    const c = centroidOf(pins);
    const statics = [];
    const baseGeo = cachedGeometry('btn-base', ()=>new RoundedBoxGeometry(3.05, 0.62, 2.85, 2, 0.07));
    const base = new THREE.Mesh(baseGeo, plastic(0x1c1c1f, 0.55));
    base.position.set(c.x, 0.14 + 0.31, c.z);
    statics.push(base);
    const plateGeo = cachedGeometry('btn-plate', ()=>{
        const shape = roundedRectPath(2.95, 2.78, 0.3);
        const hole = new THREE.Path();
        hole.absarc(0, 0, 0.74, 0, Math.PI * 2, true);
        shape.holes.push(hole);
        const g = new THREE.ExtrudeGeometry(shape, {
            depth: 0.09,
            bevelEnabled: false,
            curveSegments: 12
        });
        g.rotateX(-Math.PI / 2);
        return g;
    });
    const plate = new THREE.Mesh(plateGeo, metal(0xd5d8dc, 0.45));
    plate.position.set(c.x, 0.74, c.z);
    statics.push(plate);
    const stakeGeo = cachedGeometry('btn-stake', ()=>new THREE.CylinderGeometry(0.19, 0.21, 0.1, 12));
    for (const sx of [
        -1,
        1
    ]){
        for (const sz of [
            -1,
            1
        ]){
            const stake = new THREE.Mesh(stakeGeo, plastic(0x1c1c1f, 0.55));
            stake.position.set(c.x + sx * (2.95 / 2 - 0.34), 0.88, c.z + sz * (2.78 / 2 - 0.34));
            statics.push(stake);
        }
    }
    const capGeo = cachedGeometry('btn-cap', ()=>new THREE.CylinderGeometry(0.58, 0.66, 0.56, 20));
    const cap = new THREE.Mesh(capGeo, plastic(0x111114, 0.45));
    const capRestY = 0.98;
    cap.position.set(c.x, capRestY, c.z);
    group.add(cap);
    for (const p of pins){
        const sz = p.z >= c.z ? 1 : -1;
        const path = roundedPath([
            new THREE.Vector3(p.x, HOLE_DEPTH, p.z),
            new THREE.Vector3(p.x, 0.16, p.z + 0.42 * sz),
            new THREE.Vector3(p.x, 0.42, p.z + 0.18 * sz),
            new THREE.Vector3(p.x, 0.5, p.z - 0.2 * sz)
        ]);
        statics.push(new THREE.Mesh(new THREE.TubeGeometry(path, 16, 0.055, 7, false), metal()));
    }
    for (const m of mergeStatic(statics))group.add(m);
    const apply = (pressed)=>{
        cap.position.y = capRestY - (pressed ? 0.16 : 0);
    };
    apply(paramOf(comp.params, entry, 'pressed') === true);
    return {
        object: group,
        pinWorld: pins.map((p)=>p.clone()),
        update: (c2, e2, telemetry)=>{
            apply(telemetry?.pressed ?? paramOf(c2.params, e2, 'pressed') === true);
        }
    };
}
function buildSlideSwitch(comp, entry, pins) {
    const group = new THREE.Group();
    const c = centroidOf(pins);
    const f = frameBetween(pins[0], pins[pins.length - 1]);
    let spanX = 0;
    for (const p of pins){
        spanX = Math.max(spanX, Math.abs(p.clone().sub(c).dot(f.dir)) * 2);
    }
    const bodyW = Math.max(3.3, spanX + 1.3);
    const baseY = 0.1;
    const baseH = 0.34;
    const shellH = 0.6;
    const plateY = baseY + baseH + shellH;
    const slotL = Math.min(bodyW - 1.6, 2.2);
    const frame = new THREE.Group();
    frame.position.set(c.x, 0, c.z);
    frame.rotation.y = f.angleY;
    const statics = [];
    const baseGeo = cachedGeometry(`slide-base:${bodyW.toFixed(2)}`, ()=>new THREE.BoxGeometry(bodyW, baseH, 1.36));
    const phenolic = cachedMaterial('slide-phenolic', ()=>new THREE.MeshPhysicalMaterial({
            color: 0xb08a5e,
            roughness: 0.75,
            metalness: 0
        }));
    const base = new THREE.Mesh(baseGeo, phenolic);
    base.position.y = baseY + baseH / 2;
    statics.push(base);
    const shellGeo = cachedGeometry(`slide-shell:${bodyW.toFixed(2)}`, ()=>new RoundedBoxGeometry(bodyW - 0.06, shellH, 1.28, 2, 0.05));
    const shell = new THREE.Mesh(shellGeo, metal(0x868c94, 0.34));
    shell.position.y = baseY + baseH + shellH / 2;
    statics.push(shell);
    const cavityGeo = cachedGeometry(`slide-cavity:${slotL.toFixed(2)}`, ()=>new THREE.BoxGeometry(slotL + 0.3, 0.3, 0.62));
    const cavityMat = cachedMaterial('slide-cavity-mat', ()=>new THREE.MeshPhysicalMaterial({
            color: 0x040405,
            roughness: 1.0,
            metalness: 0
        }));
    const cavity = new THREE.Mesh(cavityGeo, cavityMat);
    cavity.position.y = plateY - 0.24;
    statics.push(cavity);
    const plateGeo = cachedGeometry(`slide-plate:${bodyW.toFixed(2)}:${slotL.toFixed(2)}`, ()=>{
        const shape = roundedRectPath(bodyW, 1.34, 0.08);
        const hole = new THREE.Path();
        const hw = slotL / 2;
        hole.moveTo(-hw, -0.25);
        hole.lineTo(-hw, 0.25);
        hole.lineTo(hw, 0.25);
        hole.lineTo(hw, -0.25);
        hole.closePath();
        shape.holes.push(hole);
        const g = new THREE.ExtrudeGeometry(shape, {
            depth: 0.07,
            bevelEnabled: false,
            curveSegments: 6
        });
        g.rotateX(-Math.PI / 2);
        return g;
    });
    const plate = new THREE.Mesh(plateGeo, metal(0x8f959d, 0.3));
    plate.position.y = plateY;
    statics.push(plate);
    const earGeo = cachedGeometry('slide-ear', ()=>{
        const shape = roundedRectPath(0.44, 0.5, 0.1);
        const hole = new THREE.Path();
        hole.absarc(0.04, 0, 0.1, 0, Math.PI * 2, true);
        shape.holes.push(hole);
        const g = new THREE.ExtrudeGeometry(shape, {
            depth: 0.05,
            bevelEnabled: false,
            curveSegments: 8
        });
        g.rotateX(-Math.PI / 2);
        return g;
    });
    for (const sx of [
        -1,
        1
    ]){
        const ear = new THREE.Mesh(earGeo, metal(0x868c94, 0.34));
        ear.position.set(sx * (bodyW / 2 + 0.2), plateY - 0.01, 0);
        ear.rotation.y = sx > 0 ? 0 : Math.PI;
        statics.push(ear);
    }
    const knob = new THREE.Group();
    const knobParts = [];
    const stemGeo = cachedGeometry('slide-stem', ()=>new THREE.BoxGeometry(0.36, 0.62, 0.42));
    const knobMat = plastic(0x18181b, 0.5);
    const stem = new THREE.Mesh(stemGeo, knobMat);
    stem.position.y = plateY + 0.16;
    knobParts.push(stem);
    const capGeo = cachedGeometry('slide-knob', ()=>new RoundedBoxGeometry(0.58, 0.42, 0.62, 1, 0.06));
    const cap = new THREE.Mesh(capGeo, knobMat);
    cap.position.y = plateY + 0.52;
    knobParts.push(cap);
    const ridgeGeo = cachedGeometry('slide-ridge', ()=>new THREE.BoxGeometry(0.08, 0.06, 0.6));
    for (const rx of [
        -0.17,
        0,
        0.17
    ]){
        const ridge = new THREE.Mesh(ridgeGeo, plastic(0x232328, 0.45));
        ridge.position.set(rx, plateY + 0.74, 0);
        knobParts.push(ridge);
    }
    for (const m of mergeStatic(knobParts))knob.add(m);
    frame.add(knob);
    group.add(frame);
    const legH = baseY + 0.15 - HOLE_DEPTH;
    const pinGeo = cachedGeometry(`slide-pin:${legH.toFixed(2)}`, ()=>new THREE.BoxGeometry(0.1, legH, 0.05));
    const cosA = Math.cos(f.angleY);
    const sinA = Math.sin(f.angleY);
    for (const p of pins){
        const dx = p.x - c.x;
        const dz = p.z - c.z;
        const lx = dx * cosA - dz * sinA;
        const lz = dx * sinA + dz * cosA;
        const pin = new THREE.Mesh(pinGeo, metal());
        pin.position.set(lx, HOLE_DEPTH + legH / 2, lz);
        statics.push(pin);
    }
    for (const m of mergeStatic(statics))frame.add(m);
    const throwX = slotL / 2 - 0.28;
    const apply = (state)=>{
        knob.position.x = state === 'b' ? throwX : -throwX;
    };
    apply(String(paramOf(comp.params, entry, 'state') ?? 'a'));
    return {
        object: group,
        pinWorld: pins.map((p)=>p.clone()),
        update: (c2, e2)=>{
            apply(String(paramOf(c2.params, e2, 'state') ?? 'a'));
        }
    };
}
function buildDipSwitch(comp, entry, pins) {
    const group = new THREE.Group();
    let minX = Infinity;
    let maxX = -Infinity;
    let zSum = 0;
    for (const p of pins){
        minX = Math.min(minX, p.x);
        maxX = Math.max(maxX, p.x);
        zSum += p.z;
    }
    const zc = pins.length ? zSum / pins.length : 0;
    const span = maxX - minX;
    const baseY = 0.25;
    const bodyH = 0.78;
    const topY = baseY + bodyH;
    const cx = (minX + maxX) / 2;
    const bodyD = 2.6;
    const body = new THREE.Mesh(draftBodyGeometry(span + 1.6, bodyH, bodyD, 0.08), moldedRed());
    body.position.set(cx, baseY, zc);
    group.add(body);
    const onLbl = topLabel('ON', 0.7, 0.36, {
        w: 128,
        h: 64,
        fg: '#f2ece4'
    });
    if (onLbl) {
        onLbl.position.set(minX - 0.45, topY + 0.02, zc - 0.92);
        group.add(onLbl);
    }
    const statics = [];
    const wellGeo = cachedGeometry('dipsw-well', ()=>new THREE.BoxGeometry(0.56, 0.04, 1.45));
    const wellMat = cachedMaterial('dipsw-well-mat', ()=>new THREE.MeshPhysicalMaterial({
            color: 0x551714,
            roughness: 0.7,
            metalness: 0
        }));
    const leverGeo = cachedGeometry('dipsw-lever', ()=>new RoundedBoxGeometry(0.4, 0.26, 0.48, 1, 0.04));
    const leverMat = plastic(0xf2f0e6, 0.4);
    const levers = [];
    const switchCount = Math.max(1, Math.floor(pins.length / 2));
    for(let i = 0; i < switchCount; i++){
        const x = span >= 1 ? minX + i * span / (switchCount - 1 || 1) : cx;
        const well = new THREE.Mesh(wellGeo, wellMat);
        well.position.set(x, topY + 0.02, zc);
        statics.push(well);
        const lever = new THREE.Mesh(leverGeo, leverMat);
        lever.position.set(x, topY + 0.12, zc);
        group.add(lever);
        levers.push(lever);
    }
    const nums = numberStripLabel(switchCount, span);
    if (nums) {
        nums.position.set(cx, topY + 0.018, zc + 0.92);
        group.add(nums);
    }
    for (const p of pins){
        const reach = Math.abs(p.z - zc) - bodyD / 2;
        statics.push(gullWingLeg(p, zc, {
            enterY: baseY + bodyH * 0.4,
            reach,
            width: 0.34
        }));
    }
    for (const m of mergeStatic(statics))group.add(m);
    const apply = (on)=>{
        for(let i = 0; i < levers.length; i++){
            levers[i].position.z = zc + (on[i] === '1' ? -0.42 : 0.42);
        }
    };
    apply(String(paramOf(comp.params, entry, 'on') ?? '00000000'));
    return {
        object: group,
        pinWorld: pins.map((p)=>p.clone()),
        update: (c2, e2)=>{
            apply(String(paramOf(c2.params, e2, 'on') ?? '00000000'));
        }
    };
}
function numberStripLabel(count, span) {
    if (typeof document === 'undefined') return null;
    const h = 0.34;
    const w = span + h;
    const H = 64;
    const W = Math.min(2048, Math.max(H, Math.round(w / h * H)));
    const key = `dipsw-nums:${count}:${span.toFixed(2)}`;
    const mat = cachedMaterial(key, ()=>{
        const canvas = document.createElement('canvas');
        canvas.width = W;
        canvas.height = H;
        const ctx = canvas.getContext('2d');
        if (ctx) {
            ctx.clearRect(0, 0, W, H);
            ctx.fillStyle = '#f2ece4';
            ctx.font = `bold ${Math.floor(H * 0.62)}px "Helvetica Neue", Arial, sans-serif`;
            ctx.textAlign = 'center';
            ctx.textBaseline = 'middle';
            for(let i = 0; i < count; i++){
                const x = span >= 1 ? h / 2 + i * span / (count - 1 || 1) : w / 2;
                ctx.fillText(String(i + 1), x / w * W, H / 2 + 1);
            }
        }
        const tex = new THREE.CanvasTexture(canvas);
        tex.colorSpace = THREE.SRGBColorSpace;
        tex.anisotropy = 4;
        markShared(tex);
        return new THREE.MeshBasicMaterial({
            map: tex,
            transparent: true,
            depthWrite: false
        });
    });
    const geo = cachedGeometry(`toplabel:${w.toFixed(2)}x${h.toFixed(2)}`, ()=>{
        const g = new THREE.PlaneGeometry(w, h);
        g.rotateX(-Math.PI / 2);
        return g;
    });
    return new THREE.Mesh(geo, mat);
}
function moldedRed() {
    return cachedMaterial('dipsw-body', ()=>new THREE.MeshPhysicalMaterial({
            color: 0x86211c,
            roughness: 0.5,
            metalness: 0,
            clearcoat: 0.2,
            clearcoatRoughness: 0.4
        }));
}

return {buildButton,buildSlideSwitch,buildDipSwitch}})();
const $28=(()=>{
const STAPLE_MAX_SPAN = 3;
const STAPLE_RISE = 0.7;
const ENTRY_RISE = 0.5;
const ARC_MIN_APEX = 0.9;
const ARC_APEX_PER_UNIT = 0.1;
const ARC_APEX_CAP = 2.2;
const WIRE_CLEARANCE = 0.45;
const OBSTACLE_CLEARANCE = 0.35;
const LIFT_STEP = 0.55;
const MAX_BUMP_TIERS = 8;
const LATERAL_STEP = 0.35;
const LATERAL_MAX_STEPS = 3;
const LATERAL_COST = 0.7;
const LATERAL_COST_COMPONENT = 2.4;
const LATERAL_RAMP = 0.3;
const MARGIN_TIE_EPS = 0.05;
const BASE_SAMPLES = 24;
const MAX_SAMPLES = 640;
const SAMPLE_SPACING = 0.3;
const CLIMB_RUN = 1.6;
const CLIMB_RUN_PER_LIFT = 1.1;
const STAPLE_ARC_LIFT = 1.5;
const SHARED_R2 = 0.9 * 0.9;
const EPS_LEN = 1e-4;
const CELL = 2 * WIRE_CLEARANCE;
const CELL_FAT = 2.2;
const BODY_FAT_PAD = 0.1;
const BODY_GROUND_CLEAR = 0.18;
const MIN_LEAD_RUN = 0.3;
const BODY_AXIS_SPACING = 0.25;
const V_BASE_Y = 0.4;
const V_TOP_RISE = 0.5;
const V_LOOP_CLEARANCE = 0.18;
const TILT_STEP = 0.12;
const TILT_MAX_STEPS = 3;
const BODY_SOFT_AXIAL = 0.7;
const STANDING_BELOW = 0.45;
const EXIT_RUN = 1.5;
const TERMINAL_EPS2 = 1e-3 * 1e-3;
const MIN_EXIT_SPAN = 0.5;
function newGrid() {
    return {
        buckets: new Map(),
        fatBuckets: new Map(),
        data: new Float64Array(4096 * 4),
        owner: new Int32Array(4096),
        len: 0,
        maxR: 0,
        fatMinX: Infinity,
        fatMaxX: -Infinity,
        fatMinY: Infinity,
        fatMaxY: -Infinity,
        fatMinZ: Infinity,
        fatMaxZ: -Infinity
    };
}
function cellKey(ix, iy, iz) {
    return ((ix + 1024) * 4096 + (iy + 1024)) * 4096 + (iz + 1024);
}
function gridAdd(g, x, y, z, owner, r) {
    const idx = g.len;
    if (idx >= g.owner.length) {
        const data = new Float64Array(g.data.length * 2);
        data.set(g.data);
        g.data = data;
        const own = new Int32Array(g.owner.length * 2);
        own.set(g.owner);
        g.owner = own;
    }
    const o4 = idx * 4;
    g.data[o4] = x;
    g.data[o4 + 1] = y;
    g.data[o4 + 2] = z;
    g.data[o4 + 3] = r;
    g.owner[idx] = owner;
    g.len = idx + 1;
    const fat = r > 0;
    if (fat) {
        if (r > g.maxR) g.maxR = r;
        if (x < g.fatMinX) g.fatMinX = x;
        if (x > g.fatMaxX) g.fatMaxX = x;
        if (y < g.fatMinY) g.fatMinY = y;
        if (y > g.fatMaxY) g.fatMaxY = y;
        if (z < g.fatMinZ) g.fatMinZ = z;
        if (z > g.fatMaxZ) g.fatMaxZ = z;
    }
    const cell = fat ? CELL_FAT : CELL;
    const key = cellKey(Math.floor(x / cell), Math.floor(y / cell), Math.floor(z / cell));
    const buckets = fat ? g.fatBuckets : g.buckets;
    const bucket = buckets.get(key);
    if (bucket) bucket.push(idx);
    else buckets.set(key, [
        idx
    ]);
}
function prep(w) {
    const dx = w.bx - w.ax;
    const dz = w.bz - w.az;
    const len = Math.hypot(dx, dz);
    const degenerate = len < EPS_LEN;
    const ux = degenerate ? 1 : dx / len;
    const uz = degenerate ? 0 : dz / len;
    const style = len < STAPLE_MAX_SPAN ? 'staple' : 'arc';
    const baseLift = style === 'staple' ? STAPLE_RISE : Math.max(ARC_MIN_APEX, Math.min(ARC_APEX_CAP, ARC_APEX_PER_UNIT * len));
    return {
        id: w.id,
        kind: 'wire',
        ax: w.ax,
        az: w.az,
        bx: w.bx,
        bz: w.bz,
        len,
        ux,
        uz,
        px: -uz,
        pz: ux,
        style,
        baseLift,
        bodyLen: 0,
        bodyR: 0,
        standing: 0,
        midX: NaN,
        midZ: NaN,
        exitA: null,
        exitB: null
    };
}
function prepComponent(c) {
    const dx = c.bx - c.ax;
    const dz = c.bz - c.az;
    const len = Math.hypot(dx, dz);
    const degenerate = len < EPS_LEN;
    const ux = degenerate ? 1 : dx / len;
    const uz = degenerate ? 0 : dz / len;
    const standing = Math.max(0, c.body.standing ?? 0);
    const bodyLen = standing > 0 ? Math.max(0.2, Math.min(c.body.length, Math.max(0.7, len))) : Math.max(0.2, c.body.length);
    const bodyR = Math.max(0.05, c.body.diameter / 2) + BODY_FAT_PAD;
    const style = standing > 0 || len >= STAPLE_MAX_SPAN ? 'span' : 'vertical';
    return {
        id: c.id,
        kind: 'component',
        ax: c.ax,
        az: c.az,
        bx: c.bx,
        bz: c.bz,
        len,
        ux,
        uz,
        px: -uz,
        pz: ux,
        style,
        baseLift: standing > 0 ? Math.max(ARC_MIN_APEX, bodyR + 0.35) : Math.max(ENTRY_RISE + 0.12, bodyR + BODY_GROUND_CLEAR),
        bodyLen,
        bodyR,
        standing,
        midX: c.mid ? c.mid.x : NaN,
        midZ: c.mid ? c.mid.z : NaN,
        exitA: null,
        exitB: null
    };
}
function prepItem(item) {
    return item.kind === 'component' ? prepComponent(item) : prep(item);
}
function findExit(x, z, instruments) {
    for (const inst of instruments){
        for (const t of inst.terminals){
            const dx = x - t.x;
            const dz = z - t.z;
            if (dx * dx + dz * dz < TERMINAL_EPS2) {
                const len = Math.hypot(t.exitDir.x, t.exitDir.z);
                if (len < EPS_LEN) return null;
                return {
                    x: t.x,
                    z: t.z,
                    dx: t.exitDir.x / len,
                    dz: t.exitDir.z / len
                };
            }
        }
    }
    return null;
}
function prepItemWithExits(item, instruments) {
    if (item.kind === 'component' || instruments.length === 0) return prepItem(item);
    const exitA = findExit(item.ax, item.az, instruments);
    const exitB = findExit(item.bx, item.bz, instruments);
    if (!exitA && !exitB) return prepItem(item);
    const ax = exitA ? exitA.x + exitA.dx * EXIT_RUN : item.ax;
    const az = exitA ? exitA.z + exitA.dz * EXIT_RUN : item.az;
    const bx = exitB ? exitB.x + exitB.dx * EXIT_RUN : item.bx;
    const bz = exitB ? exitB.z + exitB.dz * EXIT_RUN : item.bz;
    if (Math.hypot(bx - ax, bz - az) < MIN_EXIT_SPAN) return prepItem(item);
    const p = prep({
        id: item.id,
        ax,
        az,
        bx,
        bz
    });
    p.exitA = exitA;
    p.exitB = exitB;
    return p;
}
function instrumentBox(inst) {
    return {
        minX: inst.minX,
        maxX: inst.maxX,
        minZ: inst.minZ,
        maxZ: inst.maxZ,
        height: inst.height
    };
}
function climbRun(len, lift) {
    return Math.min(len / 2, Math.max(CLIMB_RUN, (lift - ENTRY_RISE) * CLIMB_RUN_PER_LIFT));
}
function styleFor(w, lift) {
    if (w.style === 'staple' && lift >= STAPLE_ARC_LIFT && w.len >= 1) return 'arc';
    return w.style === 'arc' ? 'arc' : 'staple';
}
function aerialY(s, len, lift) {
    const r = climbRun(len, lift);
    const t = Math.min(1, s / r, (len - s) / r);
    return ENTRY_RISE + (lift - ENTRY_RISE) * Math.sin(Math.PI / 2 * Math.max(0, t));
}
function lateralRamped(s, len, lateral, ramp) {
    if (lateral === 0 || len < EPS_LEN) return 0;
    const r = Math.min(ramp, len / 4);
    return lateral * Math.max(0, Math.min(1, s / r, (len - s) / r));
}
function lateralAt(s, len, lateral) {
    return lateralRamped(s, len, lateral, LATERAL_RAMP);
}
function pathSlope(w, s, lift, lateral) {
    let gy = 0;
    if (styleFor(w, lift) === 'arc') {
        const r = climbRun(w.len, lift);
        const t = Math.min(1, s / r, (w.len - s) / r);
        if (t < 1) gy = (lift - ENTRY_RISE) * Math.PI / (2 * r) * Math.cos(Math.PI / 2 * t);
    }
    if (lateral !== 0) {
        const r = Math.min(LATERAL_RAMP, w.len / 4);
        if (s < r || s > w.len - r) {
            const gl = Math.abs(lateral) / r;
            return Math.hypot(gy, gl);
        }
    }
    return gy;
}
function resetBounds(bb) {
    bb.minX = Infinity;
    bb.maxX = -Infinity;
    bb.minY = Infinity;
    bb.maxY = -Infinity;
    bb.minZ = Infinity;
    bb.maxZ = -Infinity;
}
const FIXED_RANGES = [];
const FIXED_SAVED = [];
let BIND_IDX = -1;
function saveFixedRanges() {
    FIXED_SAVED.length = 0;
    for (const v of FIXED_RANGES)FIXED_SAVED.push(v);
}
function bindIsFixed() {
    if (BIND_IDX < 0) return false;
    for(let k = 0; k < FIXED_SAVED.length; k += 2){
        if (BIND_IDX >= FIXED_SAVED[k] && BIND_IDX < FIXED_SAVED[k + 1]) return true;
    }
    return false;
}
function samplePath(w, lift, lateral, out, bb) {
    resetBounds(bb);
    let count = 0;
    const push = (x, y, z)=>{
        if (count >= MAX_SAMPLES) return;
        out[3 * count] = x;
        out[3 * count + 1] = y;
        out[3 * count + 2] = z;
        count++;
        if (x < bb.minX) bb.minX = x;
        if (x > bb.maxX) bb.maxX = x;
        if (y < bb.minY) bb.minY = y;
        if (y > bb.maxY) bb.maxY = y;
        if (z < bb.minZ) bb.minZ = z;
        if (z > bb.maxZ) bb.maxZ = z;
    };
    const style = styleFor(w, lift);
    const legs = style === 'staple' ? lift : ENTRY_RISE;
    const aerial3d = w.len + (style === 'arc' ? 2 * (lift - ENTRY_RISE) : 0) + 2 * Math.abs(lateral);
    const total3d = 2 * legs + aerial3d;
    const spacing = Math.max(Math.min(SAMPLE_SPACING, total3d / (BASE_SAMPLES - 1)), total3d / (MAX_SAMPLES - 32));
    const aBase = w.exitA ? ENTRY_RISE : 0;
    const bBase = w.exitB ? ENTRY_RISE : 0;
    const aSpan = legs - aBase;
    const kLegA = aSpan > 1e-9 ? Math.max(1, Math.ceil(aSpan / spacing)) : 0;
    for(let i = 0; i < kLegA; i++)push(w.ax, aBase + aSpan * i / kLegA, w.az);
    if (w.len < EPS_LEN) {
        push(w.ax, legs, w.az);
        for(let i = kLegA - 1; i >= 0; i--)push(w.bx, legs * i / kLegA, w.bz);
        FIXED_RANGES.length = 0;
        return count;
    }
    let s = 0;
    for(;;){
        const lat = lateralAt(s, w.len, lateral);
        const y = style === 'staple' ? lift : aerialY(s, w.len, lift);
        push(w.ax + w.ux * s + w.px * lat, y, w.az + w.uz * s + w.pz * lat);
        if (s >= w.len) break;
        const g1 = pathSlope(w, s, lift, lateral);
        let ds = spacing / Math.sqrt(1 + g1 * g1);
        const g2 = pathSlope(w, Math.min(w.len, s + ds), lift, lateral);
        if (g2 > g1) ds = spacing / Math.sqrt(1 + g2 * g2);
        s = Math.min(w.len, s + Math.max(ds, 0.02));
    }
    const bSpan = legs - bBase;
    const kLegB = bSpan > 1e-9 ? Math.max(1, Math.ceil(bSpan / spacing)) : 0;
    const bLegStart = count;
    for(let i = kLegB - 1; i >= 0; i--)push(w.bx, bBase + bSpan * i / kLegB, w.bz);
    FIXED_RANGES.length = 0;
    if (style === 'arc') {
        if (kLegA > 0) FIXED_RANGES.push(0, kLegA);
        if (kLegB > 0) FIXED_RANGES.push(bLegStart, count);
    }
    return count;
}
function arcStations(len, lift) {
    const r = climbRun(len, lift);
    const out = [
        r * 0.55,
        r
    ];
    const m = Math.max(3, Math.min(13, 2 * Math.round(len / 6) + 1));
    for(let j = 1; j <= m; j++){
        const s = len * j / (m + 1);
        if (s > r + 0.25 && s < len - r - 0.25) out.push(s);
    }
    out.push(len - r, len - r * 0.55);
    out.sort((a, b)=>a - b);
    const dedup = [];
    for (const s of out){
        if (dedup.length === 0 || s - dedup[dedup.length - 1] > 0.2) dedup.push(s);
    }
    return dedup;
}
function pushExitRun(pts, e) {
    pts.push({
        x: e.x,
        y: 0,
        z: e.z
    });
    pts.push({
        x: e.x,
        y: ENTRY_RISE,
        z: e.z
    });
    pts.push({
        x: e.x + e.dx * (EXIT_RUN / 2),
        y: ENTRY_RISE,
        z: e.z + e.dz * (EXIT_RUN / 2)
    });
}
function buildWaypoints(w, lift, lateral) {
    const pts = [];
    if (w.exitA) pushExitRun(pts, w.exitA);
    else pts.push({
        x: w.ax,
        y: 0,
        z: w.az
    });
    if (w.len < EPS_LEN) {
        pts.push({
            x: w.ax - 0.12,
            y: lift * 0.55,
            z: w.az
        });
        pts.push({
            x: w.ax,
            y: lift,
            z: w.az
        });
        pts.push({
            x: w.ax + 0.12,
            y: lift * 0.55,
            z: w.az
        });
        pts.push({
            x: w.bx,
            y: 0,
            z: w.bz
        });
        return pts;
    }
    const aerial = (s, y)=>{
        const lat = lateralAt(s, w.len, lateral);
        pts.push({
            x: w.ax + w.ux * s + w.px * lat,
            y,
            z: w.az + w.uz * s + w.pz * lat
        });
    };
    const withRampKnees = (stations)=>{
        if (lateral === 0) return stations;
        const r = Math.min(LATERAL_RAMP, w.len / 4);
        for (const s of [
            r,
            w.len - r
        ]){
            if (!stations.some((q)=>Math.abs(q - s) < 0.12)) stations.push(s);
        }
        return stations.sort((a, b)=>a - b);
    };
    if (styleFor(w, lift) === 'staple') {
        if (w.exitA) pts.push({
            x: w.ax,
            y: ENTRY_RISE,
            z: w.az
        });
        pts.push({
            x: w.ax,
            y: lift,
            z: w.az
        });
        const fractions = w.len >= 1.5 ? [
            0.25,
            0.5,
            0.75
        ] : [
            0.5
        ];
        for (const s of withRampKnees(fractions.map((f)=>f * w.len)))aerial(s, lift);
        pts.push({
            x: w.bx,
            y: lift,
            z: w.bz
        });
        if (w.exitB) pts.push({
            x: w.bx,
            y: ENTRY_RISE,
            z: w.bz
        });
    } else {
        pts.push({
            x: w.ax,
            y: ENTRY_RISE,
            z: w.az
        });
        for (const s of withRampKnees(arcStations(w.len, lift)))aerial(s, aerialY(s, w.len, lift));
        pts.push({
            x: w.bx,
            y: ENTRY_RISE,
            z: w.bz
        });
    }
    if (w.exitB) {
        pts.push({
            x: w.exitB.x + w.exitB.dx * (EXIT_RUN / 2),
            y: ENTRY_RISE,
            z: w.exitB.z + w.exitB.dz * (EXIT_RUN / 2)
        });
        pts.push({
            x: w.exitB.x,
            y: ENTRY_RISE,
            z: w.exitB.z
        });
        pts.push({
            x: w.exitB.x,
            y: 0,
            z: w.exitB.z
        });
    } else {
        pts.push({
            x: w.bx,
            y: 0,
            z: w.bz
        });
    }
    return pts;
}
function spanFlat(w) {
    const flatLen = Math.min(w.bodyLen, Math.max(0.2, w.len - 2 * MIN_LEAD_RUN));
    const r = Math.max(0.1, (w.len - flatLen) / 2);
    return {
        r,
        s0: r,
        s1: w.len - r
    };
}
function spanYAt(s, len, lift, r) {
    const t = Math.min(1, s / r, (len - s) / r);
    return ENTRY_RISE + (lift - ENTRY_RISE) * Math.sin(Math.PI / 2 * Math.max(0, t));
}
function spanSlopeAt(w, s, lift, lateral, r, lramp) {
    let gy = 0;
    const t = Math.min(1, s / r, (w.len - s) / r);
    if (t < 1) {
        gy = (lift - ENTRY_RISE) * Math.PI / (2 * r) * Math.cos(Math.PI / 2 * Math.max(0, t));
    }
    if (lateral !== 0) {
        const rl = Math.min(lramp, w.len / 4);
        if (s < rl || s > w.len - rl) return Math.hypot(gy, Math.abs(lateral) / rl);
    }
    return gy;
}
function sampleSpan(w, lift, lateral, out, rads, bb) {
    resetBounds(bb);
    let count = 0;
    const push = (x, y, z, r)=>{
        if (count >= MAX_SAMPLES) return;
        out[3 * count] = x;
        out[3 * count + 1] = y;
        out[3 * count + 2] = z;
        rads[count] = r;
        count++;
        if (x < bb.minX) bb.minX = x;
        if (x > bb.maxX) bb.maxX = x;
        if (y < bb.minY) bb.minY = y;
        if (y > bb.maxY) bb.maxY = y;
        if (z < bb.minZ) bb.minZ = z;
        if (z > bb.maxZ) bb.maxZ = z;
    };
    const { r } = spanFlat(w);
    const lramp = Math.min(LATERAL_RAMP, r);
    const total3d = 2 * ENTRY_RISE + w.len + 2 * (lift - ENTRY_RISE) + 2 * Math.abs(lateral) + w.bodyLen + lift;
    const spacing = Math.max(Math.min(SAMPLE_SPACING, total3d / (BASE_SAMPLES - 1)), total3d / (MAX_SAMPLES - 32));
    const kLeg = Math.max(1, Math.ceil(ENTRY_RISE / spacing));
    for(let i = 0; i < kLeg; i++)push(w.ax, ENTRY_RISE * i / kLeg, w.az, 0);
    let s = 0;
    for(;;){
        const lat = lateralRamped(s, w.len, lateral, lramp);
        push(w.ax + w.ux * s + w.px * lat, spanYAt(s, w.len, lift, r), w.az + w.uz * s + w.pz * lat, 0);
        if (s >= w.len) break;
        const g1 = spanSlopeAt(w, s, lift, lateral, r, lramp);
        let ds = spacing / Math.sqrt(1 + g1 * g1);
        const g2 = spanSlopeAt(w, Math.min(w.len, s + ds), lift, lateral, r, lramp);
        if (g2 > g1) ds = spacing / Math.sqrt(1 + g2 * g2);
        s = Math.min(w.len, s + Math.max(ds, 0.02));
    }
    const bLegStart = count;
    for(let i = kLeg - 1; i >= 0; i--)push(w.bx, ENTRY_RISE * i / kLeg, w.bz, 0);
    FIXED_RANGES.length = 0;
    FIXED_RANGES.push(0, kLeg, bLegStart, count);
    const latC = lateralRamped(w.len / 2, w.len, lateral, lramp);
    if (w.standing > 0) {
        const cx = w.ax + w.ux * (w.len / 2) + w.px * latC;
        const cz = w.az + w.uz * (w.len / 2) + w.pz * latC;
        const y0 = Math.max(0.08, lift - STANDING_BELOW);
        const y1 = lift - STANDING_BELOW + w.standing;
        const kCol = Math.max(3, Math.ceil((y1 - y0) / BODY_AXIS_SPACING));
        for(let i = 0; i <= kCol; i++){
            push(cx, y0 + (y1 - y0) * i / kCol, cz, w.bodyR);
        }
    } else {
        const kBody = Math.max(2, Math.ceil(w.bodyLen / BODY_AXIS_SPACING));
        for(let i = 0; i <= kBody; i++){
            const sb = w.len / 2 - w.bodyLen / 2 + w.bodyLen * i / kBody;
            push(w.ax + w.ux * sb + w.px * latC, lift, w.az + w.uz * sb + w.pz * latC, w.bodyR);
        }
    }
    if (Number.isFinite(w.midX)) {
        const sMid = Math.max(0, Math.min(w.len, (w.midX - w.ax) * w.ux + (w.midZ - w.az) * w.uz));
        const yTop = spanYAt(sMid, w.len, lift, r);
        const kCol = Math.max(2, Math.ceil(yTop / spacing));
        for(let i = 0; i <= kCol; i++)push(w.midX, yTop * i / kCol, w.midZ, 0);
    }
    return count;
}
function buildSpanWaypoints(w, lift, lateral) {
    const { r, s0, s1 } = spanFlat(w);
    const lramp = Math.min(LATERAL_RAMP, r);
    const pts = [
        {
            x: w.ax,
            y: 0,
            z: w.az
        },
        {
            x: w.ax,
            y: ENTRY_RISE,
            z: w.az
        }
    ];
    const aerial = (s, marker)=>{
        const lat = lateralRamped(s, w.len, lateral, lramp);
        const p = {
            x: w.ax + w.ux * s + w.px * lat,
            y: spanYAt(s, w.len, lift, r),
            z: w.az + w.uz * s + w.pz * lat
        };
        if (marker) p.marker = marker;
        pts.push(p);
    };
    const rl = Math.min(lramp, w.len / 4);
    const climb = [
        r * 0.55
    ];
    if (lateral !== 0 && rl < r * 0.55 - 0.12) climb.push(rl);
    for (const s of climb.sort((a, b)=>a - b))aerial(s);
    aerial(s0, 'bodyStart');
    aerial(s1, 'bodyEnd');
    const desc = [
        w.len - r * 0.55
    ];
    if (lateral !== 0 && rl < r * 0.55 - 0.12) desc.push(w.len - rl);
    for (const s of desc.sort((a, b)=>a - b))aerial(s);
    pts.push({
        x: w.bx,
        y: ENTRY_RISE,
        z: w.bz
    });
    pts.push({
        x: w.bx,
        y: 0,
        z: w.bz
    });
    return pts;
}
function vertGeom(w, tilt, dx, dz) {
    const sin = Math.sin(tilt);
    const cos = Math.cos(tilt);
    const bottom = {
        x: w.ax,
        y: V_BASE_Y,
        z: w.az
    };
    const top = {
        x: w.ax + dx * sin * w.bodyLen,
        y: V_BASE_Y + cos * w.bodyLen,
        z: w.az + dz * sin * w.bodyLen
    };
    const rise = {
        x: top.x,
        y: top.y + V_TOP_RISE,
        z: top.z
    };
    const bEntry = {
        x: w.bx,
        y: ENTRY_RISE,
        z: w.bz
    };
    const span = Math.hypot(w.bx - w.ax, w.bz - w.az);
    const ux = span > 1e-6 ? (w.bx - w.ax) / span : 1;
    const uz = span > 1e-6 ? (w.bz - w.az) / span : 0;
    const leanTowardB = Math.max(0, ux * dx + uz * dz) * sin * w.bodyLen;
    const clear = w.bodyR + leanTowardB + V_LOOP_CLEARANCE;
    const k = Math.min(Math.max(clear, span * 0.55), span * 0.9);
    const loopMid = {
        x: w.ax + ux * k,
        y: rise.y,
        z: w.az + uz * k
    };
    return {
        bottom,
        top,
        rise,
        loopMid,
        bEntry
    };
}
function sampleVertical(w, tilt, dx, dz, out, rads, bb, forGrid) {
    resetBounds(bb);
    let count = 0;
    const push = (x, y, z, r)=>{
        if (count >= MAX_SAMPLES) return;
        out[3 * count] = x;
        out[3 * count + 1] = y;
        out[3 * count + 2] = z;
        rads[count] = r;
        count++;
        if (x < bb.minX) bb.minX = x;
        if (x > bb.maxX) bb.maxX = x;
        if (y < bb.minY) bb.minY = y;
        if (y > bb.maxY) bb.maxY = y;
        if (z < bb.minZ) bb.minZ = z;
        if (z > bb.maxZ) bb.maxZ = z;
    };
    const g = vertGeom(w, tilt, dx, dz);
    const sin = Math.sin(tilt);
    const cos = Math.cos(tilt);
    const kLeg = Math.max(2, Math.ceil(V_BASE_Y / SAMPLE_SPACING));
    for(let i = 0; i <= kLeg; i++)push(w.ax, V_BASE_Y * i / kLeg, w.az, 0);
    const soft = Math.min(BODY_SOFT_AXIAL, w.bodyLen / 2);
    const kBody = Math.max(3, Math.ceil(w.bodyLen / BODY_AXIS_SPACING));
    for(let i = 0; i <= kBody; i++){
        const a = w.bodyLen * i / kBody;
        if (!forGrid && a < soft) continue;
        push(w.ax + dx * sin * a, V_BASE_Y + cos * a, w.az + dz * sin * a, w.bodyR);
    }
    const line = (a, b)=>{
        const len = Math.hypot(b.x - a.x, b.y - a.y, b.z - a.z);
        const k = Math.max(1, Math.ceil(len / SAMPLE_SPACING));
        for(let i = 1; i <= k; i++){
            const t = i / k;
            push(a.x + (b.x - a.x) * t, a.y + (b.y - a.y) * t, a.z + (b.z - a.z) * t, 0);
        }
    };
    push(g.top.x, g.top.y, g.top.z, 0);
    line(g.top, g.rise);
    line(g.rise, g.loopMid);
    line(g.loopMid, g.bEntry);
    const bColStart = count;
    line(g.bEntry, {
        x: w.bx,
        y: 0,
        z: w.bz
    });
    if (Number.isFinite(w.midX)) {
        const k = Math.max(2, Math.ceil(ENTRY_RISE / SAMPLE_SPACING));
        for(let i = 0; i <= k; i++)push(w.midX, ENTRY_RISE * i / k, w.midZ, 0);
    }
    FIXED_RANGES.length = 0;
    FIXED_RANGES.push(0, kLeg + 1, bColStart, count);
    return count;
}
function buildVerticalWaypoints(w, g) {
    return [
        {
            x: w.ax,
            y: 0,
            z: w.az
        },
        {
            x: g.bottom.x,
            y: g.bottom.y,
            z: g.bottom.z,
            marker: 'bodyStart'
        },
        {
            x: g.top.x,
            y: g.top.y,
            z: g.top.z,
            marker: 'bodyEnd'
        },
        {
            x: g.rise.x,
            y: g.rise.y,
            z: g.rise.z
        },
        {
            x: g.loopMid.x,
            y: g.loopMid.y,
            z: g.loopMid.z
        },
        {
            x: g.bEntry.x,
            y: g.bEntry.y,
            z: g.bEntry.z
        },
        {
            x: w.bx,
            y: 0,
            z: w.bz
        }
    ];
}
function sharedEndpoints(a, b) {
    const out = [];
    const push = (x, z)=>{
        for(let k = 0; k < out.length; k += 2){
            if (out[k] === x && out[k + 1] === z) return;
        }
        out.push(x, z);
    };
    const same = (x1, z1, x2, z2)=>{
        const dx = x1 - x2;
        const dz = z1 - z2;
        return dx * dx + dz * dz < 1e-10;
    };
    if (same(a.ax, a.az, b.ax, b.az) || same(a.ax, a.az, b.bx, b.bz)) push(a.ax, a.az);
    if (same(a.bx, a.bz, b.ax, b.az) || same(a.bx, a.bz, b.bx, b.bz)) push(a.bx, a.bz);
    return out;
}
function isSharedZone(shared, x1, z1, x2, z2) {
    for(let k = 0; k < shared.length; k += 2){
        const sx = shared[k];
        const sz = shared[k + 1];
        const dx1 = x1 - sx;
        const dz1 = z1 - sz;
        if (dx1 * dx1 + dz1 * dz1 > SHARED_R2) continue;
        const dx2 = x2 - sx;
        const dz2 = z2 - sz;
        if (dx2 * dx2 + dz2 * dz2 <= SHARED_R2) return true;
    }
    return false;
}
function evaluate(w, samples, radii, maxRad, n, bb, grid, routedW, obstacles, earlyExit, abortBelow = -Infinity) {
    let margin = Infinity;
    let bindIdx = -1;
    BIND_IDX = -1;
    for (const o of obstacles){
        if (bb.maxX + maxRad < o.minX || bb.minX - maxRad > o.maxX || bb.maxZ + maxRad < o.minZ || bb.minZ - maxRad > o.maxZ) {
            continue;
        }
        const lim = o.height + OBSTACLE_CLEARANCE;
        if (bb.minY - maxRad >= lim) continue;
        for(let i = 0; i < n; i++){
            const r = radii ? radii[i] : 0;
            const x = samples[3 * i];
            if (x < o.minX - r || x > o.maxX + r) continue;
            const z = samples[3 * i + 2];
            if (z < o.minZ - r || z > o.maxZ + r) continue;
            const m = samples[3 * i + 1] - lim - r;
            if (m < margin) {
                margin = m;
                bindIdx = i;
                if (earlyExit && margin < 0) return margin;
                if (margin <= abortBelow) return margin;
            }
        }
    }
    if (routedW.length > 0) {
        let minM = Infinity;
        let bindP = -1;
        let sharedCache = null;
        const scan = (buckets, cell, reach, cache, i, x, y, z, rc)=>{
            const ix0 = Math.floor((x - reach) / cell);
            const ix1 = Math.floor((x + reach) / cell);
            const iy0 = Math.floor((y - reach) / cell);
            const iy1 = Math.floor((y + reach) / cell);
            const iz0 = Math.floor((z - reach) / cell);
            const iz1 = Math.floor((z + reach) / cell);
            if (!cache.valid || ix0 !== cache.ix0 || ix1 !== cache.ix1 || iy0 !== cache.iy0 || iy1 !== cache.iy1 || iz0 !== cache.iz0 || iz1 !== cache.iz1) {
                cache.count = 0;
                for(let ix = ix0; ix <= ix1; ix++){
                    for(let iy = iy0; iy <= iy1; iy++){
                        for(let iz = iz0; iz <= iz1; iz++){
                            const bucket = buckets.get(cellKey(ix, iy, iz));
                            if (bucket) cache.list[cache.count++] = bucket;
                        }
                    }
                }
                cache.ix0 = ix0;
                cache.ix1 = ix1;
                cache.iy0 = iy0;
                cache.iy1 = iy1;
                cache.iz0 = iz0;
                cache.iz1 = iz1;
                cache.valid = true;
            }
            const data = grid.data;
            for(let bi = 0; bi < cache.count; bi++){
                const bucket = cache.list[bi];
                for(let bj = 0; bj < bucket.length; bj++){
                    const j4 = bucket[bj] * 4;
                    const req = WIRE_CLEARANCE + rc + data[j4 + 3];
                    const dx = x - data[j4];
                    const dy = y - data[j4 + 1];
                    const dz = z - data[j4 + 2];
                    const d2 = dx * dx + dy * dy + dz * dz;
                    if (earlyExit) {
                        if (d2 >= req * req) continue;
                    } else {
                        const cap = minM + req;
                        if (cap <= 0 || d2 >= cap * cap) continue;
                    }
                    const ownerIdx = grid.owner[bucket[bj]];
                    if (ownerIdx >= PREVIEW_OWNER_LIMIT) continue;
                    sharedCache ??= new Map();
                    let shared = sharedCache.get(ownerIdx);
                    if (shared === undefined) {
                        shared = sharedEndpoints(w, routedW[ownerIdx]);
                        sharedCache.set(ownerIdx, shared);
                    }
                    if (shared.length > 0 && isSharedZone(shared, x, z, data[j4], data[j4 + 2])) {
                        continue;
                    }
                    const m = Math.sqrt(d2) - req;
                    if (earlyExit) return m;
                    if (m < minM) {
                        minM = m;
                        bindP = i;
                        if (minM <= abortBelow) return m;
                    }
                }
            }
            return NaN;
        };
        THIN_CACHE.valid = false;
        FAT_CACHE.valid = false;
        const queryFat = grid.fatBuckets.size > 0;
        for(let i = 0; i < n; i++){
            const rc = radii ? radii[i] : 0;
            const x = samples[3 * i];
            const y = samples[3 * i + 1];
            const z = samples[3 * i + 2];
            const rt = scan(grid.buckets, CELL, WIRE_CLEARANCE + rc, THIN_CACHE, i, x, y, z, rc);
            if (!Number.isNaN(rt)) return rt;
            if (queryFat) {
                const reachF = WIRE_CLEARANCE + rc + grid.maxR;
                if (x >= grid.fatMinX - reachF && x <= grid.fatMaxX + reachF && y >= grid.fatMinY - reachF && y <= grid.fatMaxY + reachF && z >= grid.fatMinZ - reachF && z <= grid.fatMaxZ + reachF) {
                    const rf = scan(grid.fatBuckets, CELL_FAT, reachF, FAT_CACHE, i, x, y, z, rc);
                    if (!Number.isNaN(rf)) return rf;
                }
            }
        }
        if (minM < margin) {
            margin = minM;
            bindIdx = bindP;
        }
    }
    BIND_IDX = bindIdx;
    return margin;
}
function buildLadder(latCost) {
    const out = [];
    for(let tier = 0; tier <= MAX_BUMP_TIERS; tier++){
        for(let l = 0; l <= LATERAL_MAX_STEPS; l++){
            out.push({
                tier,
                lat: l
            });
            if (l > 0) out.push({
                tier,
                lat: -l
            });
        }
    }
    const cost = (c)=>c.tier + latCost * Math.abs(c.lat);
    out.sort((a, b)=>cost(a) - cost(b) || a.tier - b.tier || b.lat - a.lat);
    return out;
}
const CANDIDATES = buildLadder(LATERAL_COST);
const CANDIDATES_COMPONENT = buildLadder(LATERAL_COST_COMPONENT);
function vertCandidates(w) {
    const out = [
        {
            mag: 0,
            dx: 0,
            dz: 0
        }
    ];
    const dirs = [
        [
            w.px,
            w.pz
        ],
        [
            -w.px,
            -w.pz
        ],
        [
            w.ux,
            w.uz
        ],
        [
            -w.ux,
            -w.uz
        ]
    ];
    for(let mag = 1; mag <= TILT_MAX_STEPS; mag++){
        for (const [dx, dz] of dirs)out.push({
            mag,
            dx,
            dz
        });
    }
    return out;
}
function contains(o, x, z) {
    return x >= o.minX && x <= o.maxX && z >= o.minZ && z <= o.maxZ;
}
function planReach(w) {
    if (w.kind === 'component') {
        if (w.style === 'vertical') {
            return 0.5 + w.bodyR + Math.sin(TILT_STEP * TILT_MAX_STEPS) * w.bodyLen;
        }
        return LATERAL_STEP * LATERAL_MAX_STEPS + 0.5 + w.bodyR + Math.max(0, (w.bodyLen - w.len) / 2);
    }
    return LATERAL_STEP * LATERAL_MAX_STEPS + 0.5;
}
const SCRATCH = new Float64Array(MAX_SAMPLES * 3);
const SCRATCH_R = new Float64Array(MAX_SAMPLES);
const BB = {
    minX: 0,
    maxX: 0,
    minY: 0,
    maxY: 0,
    minZ: 0,
    maxZ: 0
};
const CAND_UB = new Float64Array(64);
const CAND_S = [];
const CAND_RD = [];
const CAND_N = new Int32Array(64);
const CAND_BB = [];
for(let i = 0; i < 64; i++){
    CAND_S.push(new Float64Array(MAX_SAMPLES * 3));
    CAND_RD.push(new Float64Array(MAX_SAMPLES));
    CAND_BB.push({
        minX: 0,
        maxX: 0,
        minY: 0,
        maxY: 0,
        minZ: 0,
        maxZ: 0
    });
}
function newWindowCache() {
    return {
        ix0: 0,
        iy0: 0,
        iz0: 0,
        ix1: -1,
        iy1: -1,
        iz1: -1,
        list: [],
        count: 0,
        valid: false
    };
}
const THIN_CACHE = newWindowCache();
const FAT_CACHE = newWindowCache();
function appendExitSamples(w, out, count) {
    for (const e of [
        w.exitA,
        w.exitB
    ]){
        if (!e) continue;
        const kCol = Math.max(2, Math.ceil(ENTRY_RISE / SAMPLE_SPACING));
        for(let i = 0; i <= kCol; i++){
            if (count >= MAX_SAMPLES) return count;
            const o = 3 * count++;
            out[o] = e.x;
            out[o + 1] = ENTRY_RISE * i / kCol;
            out[o + 2] = e.z;
        }
        const kRun = Math.max(2, Math.ceil(EXIT_RUN / SAMPLE_SPACING));
        for(let i = 1; i <= kRun; i++){
            if (count >= MAX_SAMPLES) return count;
            const o = 3 * count++;
            out[o] = e.x + e.dx * EXIT_RUN * i / kRun;
            out[o + 1] = ENTRY_RISE;
            out[o + 2] = e.z + e.dz * EXIT_RUN * i / kRun;
        }
    }
    return count;
}
function routeWireItem(w, grid, routed, relevant) {
    let acceptedCi = -1;
    for(let ci = 0; ci < CANDIDATES.length; ci++){
        const c = CANDIDATES[ci];
        const lift = w.baseLift + LIFT_STEP * c.tier;
        const n = samplePath(w, lift, LATERAL_STEP * c.lat, CAND_S[ci], CAND_BB[ci]);
        CAND_N[ci] = n;
        if (ci === 0) saveFixedRanges();
        const m = evaluate(w, CAND_S[ci], null, 0, n, CAND_BB[ci], grid, routed, relevant, true);
        if (m >= 0) {
            acceptedCi = ci;
            break;
        }
        CAND_UB[ci] = m;
    }
    if (acceptedCi < 0) {
        let bestMargin = -Infinity;
        acceptedCi = 0;
        for(let ci = 0; ci < CANDIDATES.length; ci++){
            const threshold = bestMargin + MARGIN_TIE_EPS;
            if (CAND_UB[ci] <= threshold) continue;
            const margin = evaluate(w, CAND_S[ci], null, 0, CAND_N[ci], CAND_BB[ci], grid, routed, relevant, false, threshold);
            if (margin > threshold) {
                bestMargin = margin;
                acceptedCi = ci;
            }
            if (ci === 0 && bindIsFixed()) break;
        }
    }
    const accepted = CANDIDATES[acceptedCi];
    const lift = w.baseLift + LIFT_STEP * accepted.tier;
    const lat = LATERAL_STEP * accepted.lat;
    const n = appendExitSamples(w, CAND_S[acceptedCi], CAND_N[acceptedCi]);
    return {
        item: {
            waypoints: buildWaypoints(w, lift, lat),
            style: styleFor(w, lift)
        },
        n,
        samples: CAND_S[acceptedCi],
        radii: null
    };
}
function routeSpanComponent(w, grid, routed, relevant) {
    const ladder = w.standing > 0 ? CANDIDATES : CANDIDATES_COMPONENT;
    let acceptedCi = -1;
    for(let ci = 0; ci < ladder.length; ci++){
        const c = ladder[ci];
        const lift = w.baseLift + LIFT_STEP * c.tier;
        const n = sampleSpan(w, lift, LATERAL_STEP * c.lat, CAND_S[ci], CAND_RD[ci], CAND_BB[ci]);
        CAND_N[ci] = n;
        if (ci === 0) saveFixedRanges();
        const m = evaluate(w, CAND_S[ci], CAND_RD[ci], w.bodyR, n, CAND_BB[ci], grid, routed, relevant, true);
        if (m >= 0) {
            acceptedCi = ci;
            break;
        }
        CAND_UB[ci] = m;
    }
    if (acceptedCi < 0) {
        let bestMargin = -Infinity;
        acceptedCi = 0;
        for(let ci = 0; ci < ladder.length; ci++){
            const threshold = bestMargin + MARGIN_TIE_EPS;
            if (CAND_UB[ci] <= threshold) continue;
            const margin = evaluate(w, CAND_S[ci], CAND_RD[ci], w.bodyR, CAND_N[ci], CAND_BB[ci], grid, routed, relevant, false, threshold);
            if (margin > threshold) {
                bestMargin = margin;
                acceptedCi = ci;
            }
            if (ci === 0 && bindIsFixed()) break;
        }
    }
    const accepted = ladder[acceptedCi];
    const lift = w.baseLift + LIFT_STEP * accepted.tier;
    const lat = LATERAL_STEP * accepted.lat;
    const { r } = spanFlat(w);
    const latC = lateralRamped(w.len / 2, w.len, lat, Math.min(LATERAL_RAMP, r));
    const item = {
        waypoints: buildSpanWaypoints(w, lift, lat),
        style: 'span',
        bodyCenter: {
            x: w.ax + w.ux * (w.len / 2) + w.px * latC,
            y: lift,
            z: w.az + w.uz * (w.len / 2) + w.pz * latC
        },
        bodyDir: {
            x: w.ux,
            y: 0,
            z: w.uz
        }
    };
    return {
        item,
        n: CAND_N[acceptedCi],
        samples: CAND_S[acceptedCi],
        radii: CAND_RD[acceptedCi]
    };
}
function routeVerticalComponent(w, grid, routed, relevant) {
    const cands = vertCandidates(w);
    let acceptedCi = -1;
    for(let ci = 0; ci < cands.length; ci++){
        const c = cands[ci];
        const n = sampleVertical(w, TILT_STEP * c.mag, c.dx, c.dz, CAND_S[ci], CAND_RD[ci], CAND_BB[ci], false);
        CAND_N[ci] = n;
        if (ci === 0) saveFixedRanges();
        const m = evaluate(w, CAND_S[ci], CAND_RD[ci], w.bodyR, n, CAND_BB[ci], grid, routed, relevant, true);
        if (m >= 0) {
            acceptedCi = ci;
            break;
        }
        CAND_UB[ci] = m;
    }
    if (acceptedCi < 0) {
        let bestMargin = -Infinity;
        acceptedCi = 0;
        for(let ci = 0; ci < cands.length; ci++){
            const threshold = bestMargin + MARGIN_TIE_EPS;
            if (CAND_UB[ci] <= threshold) continue;
            const margin = evaluate(w, CAND_S[ci], CAND_RD[ci], w.bodyR, CAND_N[ci], CAND_BB[ci], grid, routed, relevant, false, threshold);
            if (margin > threshold) {
                bestMargin = margin;
                acceptedCi = ci;
            }
            if (ci === 0 && bindIsFixed()) break;
        }
    }
    const accepted = cands[acceptedCi];
    const tilt = TILT_STEP * accepted.mag;
    const g = vertGeom(w, tilt, accepted.dx, accepted.dz);
    const n = sampleVertical(w, tilt, accepted.dx, accepted.dz, SCRATCH, SCRATCH_R, BB, true);
    const sin = Math.sin(tilt);
    const cos = Math.cos(tilt);
    const item = {
        waypoints: buildVerticalWaypoints(w, g),
        style: 'vertical',
        bodyCenter: {
            x: w.ax + accepted.dx * sin * (w.bodyLen / 2),
            y: V_BASE_Y + cos * (w.bodyLen / 2),
            z: w.az + accepted.dz * sin * (w.bodyLen / 2)
        },
        bodyDir: {
            x: accepted.dx * sin,
            y: cos,
            z: accepted.dz * sin
        }
    };
    if (accepted.mag > 0) item.tilt = tilt;
    return {
        item,
        n,
        samples: SCRATCH,
        radii: SCRATCH_R
    };
}
function routeItem(w, grid, routed, obstacles) {
    const reach = planReach(w);
    const loX = Math.min(w.ax, w.bx) - reach;
    const hiX = Math.max(w.ax, w.bx) + reach;
    const loZ = Math.min(w.az, w.bz) - reach;
    const hiZ = Math.max(w.az, w.bz) + reach;
    const relevant = [];
    for (const o of obstacles){
        if (o.maxX < o.minX || o.maxZ < o.minZ) continue;
        if (hiX < o.minX || loX > o.maxX || hiZ < o.minZ || loZ > o.maxZ) continue;
        if (contains(o, w.ax, w.az) || contains(o, w.bx, w.bz)) continue;
        relevant.push(o);
    }
    if (w.kind === 'component') {
        return w.style === 'vertical' ? routeVerticalComponent(w, grid, routed, relevant) : routeSpanComponent(w, grid, routed, relevant);
    }
    return routeWireItem(w, grid, routed, relevant);
}
function routeOrder(a, b) {
    const ka = a.kind === 'component' ? 0 : 1;
    const kb = b.kind === 'component' ? 0 : 1;
    return ka - kb || b.len - a.len || (a.id < b.id ? -1 : a.id > b.id ? 1 : 0);
}
const WORLD_STATE = new WeakMap();
let PREVIEW_OWNER_LIMIT = Infinity;
function routeAll(items, obstacles, instruments = []) {
    const result = new Map();
    const allObstacles = instruments.length > 0 ? [
        ...obstacles,
        ...instruments.map(instrumentBox)
    ] : obstacles;
    const prepped = items.map((it)=>prepItemWithExits(it, instruments));
    prepped.sort(routeOrder);
    const grid = newGrid();
    const routed = [];
    for (const w of prepped){
        const { item, n, samples, radii } = routeItem(w, grid, routed, allObstacles);
        const ownerIdx = routed.length;
        for(let i = 0; i < n; i++){
            gridAdd(grid, samples[3 * i], samples[3 * i + 1], samples[3 * i + 2], ownerIdx, radii ? radii[i] : 0);
        }
        routed.push(w);
        result.set(w.id, item);
    }
    WORLD_STATE.set(result, {
        grid,
        routed,
        obstacles: allObstacles.slice(),
        instruments: instruments.slice()
    });
    return result;
}
function routeWires(wires, obstacles, instruments = []) {
    return routeAll(wires, obstacles, instruments);
}
function routeOne(existingRouted, candidate) {
    const state = WORLD_STATE.get(existingRouted);
    if (!state) {
        throw new Error('routeOne: world must come from routeAll()/routeWires()');
    }
    const w = prepItemWithExits(candidate, state.instruments);
    const kw = w.kind === 'component' ? 0 : 1;
    let limit = state.routed.length;
    for(let i = 0; i < state.routed.length; i++){
        const r = state.routed[i];
        const kr = r.kind === 'component' ? 0 : 1;
        if (kw < kr || kw === kr && w.len > r.len) {
            limit = i;
            break;
        }
    }
    PREVIEW_OWNER_LIMIT = limit;
    try {
        return routeItem(w, state.grid, state.routed, state.obstacles).item;
    } finally{
        PREVIEW_OWNER_LIMIT = Infinity;
    }
}
function toRoutedPose(r) {
    const i0 = r.waypoints.findIndex((p)=>p.marker === 'bodyStart');
    const i1 = r.waypoints.findIndex((p)=>p.marker === 'bodyEnd');
    const waypoints = i0 >= 0 && i1 > i0 ? [
        r.waypoints.slice(0, i0 + 1),
        r.waypoints.slice(i1).reverse()
    ] : [];
    return {
        pose: r.style,
        bodyCenter: r.bodyCenter,
        bodyDir: r.bodyDir,
        waypoints
    };
}

return {routeAll,routeWires,routeOne,toRoutedPose}})();
const $27=(()=>{
const {boardConfigOf}=$12;
const {OFFBOARD_BODY_HEIGHT,componentPinHoles,holePosition,offboardBodyRect,offboardTerminalPosition,parseHole,parseTerminalRef}=$13;
const {getEntry,paramOf}=$1;
const {routeAll,routeOne,toRoutedPose}=$28;
const TERMINAL_TOP_Y = 0.7;
const PALETTE = [
    '#d6453a',
    '#2e62d9',
    '#2fa84f',
    '#e8b73a',
    '#8e44ad',
    '#e07b2f',
    '#1fb1a9',
    '#33353a',
    '#9aa0a8',
    '#d44f9e'
];
const HEX_RE = /^#([0-9a-f]{3}|[0-9a-f]{4}|[0-9a-f]{6}|[0-9a-f]{8})$/;
const PVC_NAMES = {
    red: '#c23b32',
    blue: '#2e62d9',
    green: '#2fa84f',
    yellow: '#e8b73a',
    orange: '#e07b2f',
    purple: '#8e44ad',
    violet: '#8e44ad',
    teal: '#1fb1a9',
    cyan: '#1fb1a9',
    black: '#33353a',
    white: '#e6e3da',
    gray: '#9aa0a8',
    grey: '#9aa0a8',
    brown: '#8a5a33',
    pink: '#d44f9e'
};
function hashString(s) {
    let h = 0;
    for(let i = 0; i < s.length; i++)h = h * 31 + s.charCodeAt(i) | 0;
    return Math.abs(h);
}
function wireColorFor(wire) {
    const c = wire.color?.trim().toLowerCase();
    if (c) {
        if (HEX_RE.test(c)) return new THREE.Color(c);
        const pvc = PVC_NAMES[c];
        if (pvc) return new THREE.Color(pvc);
        if (c in THREE.Color.NAMES) return new THREE.Color(c);
    }
    return new THREE.Color(PALETTE[hashString(wire.id) % PALETTE.length]);
}
const ROUTED_BODY = {
    resistor: {
        length: 2.2,
        diameter: 0.8
    },
    diode: {
        length: 1.1,
        diameter: 0.55
    },
    inductor: {
        length: 2.0,
        diameter: 0.8
    },
    led: {
        length: 1.5,
        diameter: 0.8,
        standing: 1.45
    },
    capacitor: {
        length: 1.2,
        diameter: 0.8,
        standing: 1.2
    }
};
function routedBodyFor(type) {
    return ROUTED_BODY[type] ?? null;
}
const OBSTACLE_MARGIN = 0.4;
const DIP_HEIGHT = 1.7;
const LEADS_HEIGHT = 1.2;
const BUTTON_HEIGHT = 1.1;
const TALL_LEADS_HEIGHTS = {
    led: 1.9,
    npn: 1.85,
    pnp: 1.85,
    nmos: 1.85,
    slide_switch: 1.9,
    potentiometer: 1.9
};
const ELECTROLYTIC_HEIGHT = 1.6;
const ENTRY_RISE = 0.5;
function leadsHeightFor(comp, entry) {
    if (comp.type === 'capacitor' && paramOf(comp.params, entry, 'polarized') === true) {
        return ELECTROLYTIC_HEIGHT;
    }
    return TALL_LEADS_HEIGHTS[comp.type] ?? LEADS_HEIGHT;
}
function obstaclesForLayout(layout) {
    const out = [];
    const board = boardConfigOf(layout);
    for (const comp of layout.components){
        const entry = getEntry(comp.type);
        if (!entry || entry.placement === 'offboard' || entry.placement === 'probe') continue;
        const routedBody = ROUTED_BODY[comp.type];
        if (routedBody && !routedBody.standing) continue;
        const holes = componentPinHoles(comp, entry, board);
        if (!holes) continue;
        let minX = Infinity;
        let maxX = -Infinity;
        let minZ = Infinity;
        let maxZ = -Infinity;
        for (const h of holes){
            if (!h) continue;
            const p = holePosition(h);
            if (p.x < minX) minX = p.x;
            if (p.x > maxX) maxX = p.x;
            if (p.z < minZ) minZ = p.z;
            if (p.z > maxZ) maxZ = p.z;
        }
        if (minX > maxX) continue;
        const height = entry.placement === 'dip' ? DIP_HEIGHT : entry.placement === 'footprint' ? BUTTON_HEIGHT : leadsHeightFor(comp, entry);
        out.push({
            minX: minX - OBSTACLE_MARGIN,
            maxX: maxX + OBSTACLE_MARGIN,
            minZ: minZ - OBSTACLE_MARGIN,
            maxZ: maxZ + OBSTACLE_MARGIN,
            height
        });
    }
    return out;
}
function instrumentsForLayout(layout) {
    const out = [];
    let slot = 0;
    for (const comp of layout.components){
        const entry = getEntry(comp.type);
        if (entry?.placement !== 'offboard') continue;
        const mySlot = slot++;
        const rect = offboardBodyRect(mySlot, comp.pos);
        out.push({
            id: comp.id,
            ...rect,
            height: OFFBOARD_BODY_HEIGHT,
            terminals: entry.pins.map((_pin, i)=>{
                const p = offboardTerminalPosition(mySlot, i, comp.pos);
                return {
                    x: p.x,
                    z: p.z,
                    exitDir: {
                        x: 0,
                        z: 1
                    }
                };
            })
        });
    }
    return out;
}
let wireRouteCache = new Map();
let compRouteCache = new Map();
let plannedWorld = null;
let planSignature = '';
let planVersionCounter = 0;
function endpointKey(a, b) {
    return `${a.x.toFixed(3)},${a.y.toFixed(3)},${a.z.toFixed(3)}|` + `${b.x.toFixed(3)},${b.y.toFixed(3)},${b.z.toFixed(3)}`;
}
function waypointHash(pts) {
    let h = 0;
    for (const p of pts){
        h = h * 31 + Math.round(p.x * 100) | 0;
        h = h * 31 + Math.round(p.y * 100) | 0;
        h = h * 31 + Math.round(p.z * 100) | 0;
    }
    return (h >>> 0).toString(36);
}
function makeEndpointResolver(layout) {
    const offboard = new Map();
    let slot = 0;
    for (const comp of layout.components){
        const entry = getEntry(comp.type);
        if (entry?.placement === 'offboard') {
            offboard.set(comp.id, {
                slot: slot++,
                entry,
                pos: comp.pos
            });
        }
    }
    return (ref)=>{
        const hole = parseHole(ref);
        if (hole) {
            const p = holePosition(hole);
            return {
                x: p.x,
                y: 0,
                z: p.z
            };
        }
        const term = parseTerminalRef(ref);
        if (!term) return null;
        const rec = offboard.get(term.componentId);
        if (!rec) return null;
        const pinIdx = rec.entry.pins.indexOf(term.pin);
        if (pinIdx < 0) return null;
        const p = offboardTerminalPosition(rec.slot, pinIdx, rec.pos);
        return {
            x: p.x,
            y: TERMINAL_TOP_Y,
            z: p.z
        };
    };
}
const tmpA = new THREE.Vector3();
const tmpB = new THREE.Vector3();
function planRoutes(layout) {
    const resolve = makeEndpointResolver(layout);
    const board = boardConfigOf(layout);
    const items = [];
    const compIds = [];
    const wireMetas = [];
    const sigParts = [];
    for (const comp of layout.components){
        const body = ROUTED_BODY[comp.type];
        if (!body) continue;
        const entry = getEntry(comp.type);
        if (!entry || entry.pins.length < 2) continue;
        const holes = componentPinHoles(comp, entry, board);
        if (!holes || !holes[0] || !holes[1]) continue;
        const a = holePosition(holes[0]);
        const b = holePosition(holes[1]);
        items.push({
            id: comp.id,
            kind: 'component',
            ax: a.x,
            az: a.z,
            bx: b.x,
            bz: b.z,
            body
        });
        compIds.push(comp.id);
        sigParts.push(`c${comp.id}@${a.x.toFixed(3)},${a.z.toFixed(3)}|${b.x.toFixed(3)},${b.z.toFixed(3)}` + `#${body.length},${body.diameter},${body.standing ?? 0}`);
    }
    for (const wire of layout.wires){
        const a = resolve(wire.from);
        const b = resolve(wire.to);
        if (!a || !b) continue;
        items.push({
            id: wire.id,
            ax: a.x,
            az: a.z,
            bx: b.x,
            bz: b.z
        });
        tmpA.set(a.x, a.y, a.z);
        tmpB.set(b.x, b.y, b.z);
        wireMetas.push({
            id: wire.id,
            key: endpointKey(tmpA, tmpB),
            ya: a.y,
            yb: b.y
        });
        sigParts.push(`w${wire.id}@${endpointKey(tmpA, tmpB)}`);
    }
    const obstacles = obstaclesForLayout(layout);
    for (const o of obstacles){
        sigParts.push(`o${o.minX.toFixed(2)},${o.maxX.toFixed(2)},${o.minZ.toFixed(2)},${o.maxZ.toFixed(2)},${o.height}`);
    }
    const instruments = instrumentsForLayout(layout);
    for (const inst of instruments){
        sigParts.push(`i${inst.id}@${inst.minX.toFixed(2)},${inst.maxX.toFixed(2)},` + `${inst.minZ.toFixed(2)},${inst.maxZ.toFixed(2)}` + `#${inst.terminals.map((t)=>`${t.x.toFixed(2)},${t.z.toFixed(2)}`).join('|')}`);
    }
    const signature = sigParts.join(';');
    if (signature === planSignature && plannedWorld) return;
    planSignature = signature;
    planVersionCounter++;
    const world = routeAll(items, obstacles, instruments);
    plannedWorld = world;
    compRouteCache = new Map();
    for (const id of compIds){
        const item = world.get(id);
        if (!item || !('bodyCenter' in item)) continue;
        const path = item;
        const pose = toRoutedPose(path);
        const sig = `${path.style}${waypointHash(path.waypoints)}` + `${Math.round(path.bodyCenter.y * 100)},${Math.round(path.bodyDir.y * 100)}`;
        compRouteCache.set(id, {
            pose,
            sig
        });
    }
    wireRouteCache = new Map();
    for (const meta of wireMetas){
        const item = world.get(meta.id);
        if (!item || 'bodyCenter' in item) continue;
        wireRouteCache.set(meta.id, {
            route: item,
            key: meta.key,
            ya: meta.ya,
            yb: meta.yb
        });
    }
}
function planVersion() {
    return planVersionCounter;
}
function routedWireSignature(wireId, a, b) {
    const rec = wireRouteCache.get(wireId);
    if (!rec || rec.key !== endpointKey(a, b)) return '';
    return `${rec.route.style}${waypointHash(rec.route.waypoints)}`;
}
function routedComponentPose(componentId) {
    return compRouteCache.get(componentId)?.pose ?? null;
}
function routedComponentSignature(componentId) {
    return compRouteCache.get(componentId)?.sig ?? '';
}
const WIRE_TIP_LEN = 0.42;
const WIRE_TIP_SINK = 0.18;
function arcHeight(a, b) {
    const run = Math.hypot(b.x - a.x, b.z - a.z);
    return Math.min(2.2, Math.max(0.8, run * 0.1));
}
function wireCurve(a, b) {
    const h = arcHeight(a, b);
    const ctrl = new THREE.Vector3((a.x + b.x) / 2, Math.max(a.y, b.y) + 2 * h, (a.z + b.z) / 2);
    return new THREE.QuadraticBezierCurve3(a.clone(), ctrl, b.clone());
}
function routedCurve(waypoints, ya, yb) {
    const pts = waypoints.map((p)=>new THREE.Vector3(p.x, p.y, p.z));
    if (pts.length >= 2) {
        if (ya !== 0) {
            pts[0].y += ya;
            pts[1].y = Math.max(pts[1].y, ya + ENTRY_RISE);
        } else {
            pts[0].y = WIRE_TIP_LEN;
        }
        if (yb !== 0) {
            pts[pts.length - 1].y += yb;
            pts[pts.length - 2].y = Math.max(pts[pts.length - 2].y, yb + ENTRY_RISE);
        } else {
            pts[pts.length - 1].y = WIRE_TIP_LEN;
        }
    }
    return new THREE.CatmullRomCurve3(pts, false, 'centripetal');
}
function routedTube(waypoints, ya, yb, run, radius) {
    const segments = Math.max(16, Math.min(96, Math.round((run + 6) * 2)));
    return new THREE.TubeGeometry(routedCurve(waypoints, ya, yb), segments, radius, 8, false);
}
function wireGeometry(a, b, radius, wireId) {
    const run = Math.hypot(b.x - a.x, b.z - a.z);
    const rec = wireId !== undefined ? wireRouteCache.get(wireId) : undefined;
    if (rec && rec.key === endpointKey(a, b)) {
        return routedTube(rec.route.waypoints, rec.ya, rec.yb, run, radius);
    }
    const segments = Math.max(12, Math.min(64, Math.round((run + 4) * 1.5)));
    return new THREE.TubeGeometry(wireCurve(a, b), segments, radius, 8, false);
}
function previewWireGeometry(a, b, radius) {
    const run = Math.hypot(b.x - a.x, b.z - a.z);
    if (plannedWorld && run > 1e-6) {
        const item = routeOne(plannedWorld, {
            id: '\x00preview',
            ax: a.x,
            az: a.z,
            bx: b.x,
            bz: b.z
        });
        if (!('bodyCenter' in item)) {
            return routedTube(item.waypoints, a.y, b.y, run, radius);
        }
    }
    const segments = Math.max(12, Math.min(64, Math.round((run + 4) * 1.5)));
    return new THREE.TubeGeometry(wireCurve(a, b), segments, radius, 8, false);
}
function previewComponentPose(type, a, b) {
    const body = ROUTED_BODY[type];
    if (!body || !plannedWorld) return null;
    if (Math.hypot(b.x - a.x, b.z - a.z) < 1e-6) return null;
    const item = routeOne(plannedWorld, {
        id: '\x00ghost',
        kind: 'component',
        ax: a.x,
        az: a.z,
        bx: b.x,
        bz: b.z,
        body
    });
    if (!('bodyCenter' in item)) return null;
    return toRoutedPose(item);
}

return {TERMINAL_TOP_Y,wireColorFor,routedBodyFor,obstaclesForLayout,instrumentsForLayout,planRoutes,planVersion,routedWireSignature,routedComponentPose,routedComponentSignature,WIRE_TIP_LEN,WIRE_TIP_SINK,arcHeight,wireCurve,wireGeometry,previewWireGeometry,previewComponentPose}})();
const $26=(()=>{
const {RoundedBoxGeometry}=$24;
const {paramOf}=$1;
const {TERMINAL_TOP_Y}=$27;
const {BuildResult,HOLE_DEPTH,cachedGeometry,cachedMaterial,centroidOf,formatHz,fromHole,labelMaterial,legMesh,markShared,mergeStatic,metal,nowMs,plastic}=$18;
function buildBuzzer(_comp, _entry, pins) {
    const group = new THREE.Group();
    const c = centroidOf(pins);
    const bodyH = 0.95;
    const bodyR = 1.15;
    const baseY = 0.18;
    const bodyGroup = new THREE.Group();
    bodyGroup.position.set(c.x, baseY + bodyH / 2, c.z);
    const bodyGeo = cachedGeometry('buzzer-body', ()=>new THREE.CylinderGeometry(bodyR, bodyR, 0.95, 28));
    bodyGroup.add(new THREE.Mesh(bodyGeo, plastic(0x141414, 0.5)));
    const holeGeo = cachedGeometry('buzzer-hole', ()=>new THREE.CylinderGeometry(0.16, 0.16, 0.06, 16));
    const hole = new THREE.Mesh(holeGeo, plastic(0x000000, 0.95));
    hole.position.y = bodyH / 2 + 0.01;
    bodyGroup.add(hole);
    group.add(bodyGroup);
    const runY = 0.12;
    const entryY = baseY + 0.3;
    const entryDistMax = bodyR - 0.4;
    const legStatics = [];
    for (const p of pins){
        const out = new THREE.Vector3(p.x - c.x, 0, p.z - c.z);
        const dist = out.length();
        if (dist <= entryDistMax + 1e-6) {
            legStatics.push(legMesh(fromHole(p, new THREE.Vector3(p.x, entryY, p.z))));
        } else {
            out.multiplyScalar(entryDistMax / dist);
            legStatics.push(legMesh(fromHole(p, new THREE.Vector3(p.x, runY, p.z), new THREE.Vector3(c.x + out.x, runY, c.z + out.z), new THREE.Vector3(c.x + out.x, entryY, c.z + out.z))));
        }
    }
    for (const m of mergeStatic(legStatics))group.add(m);
    return {
        object: group,
        pinWorld: pins.map((p)=>p.clone()),
        update: (_c2, _e2, telemetry)=>{
            if (telemetry?.sounding) {
                const s = 1 + 0.04 * Math.sin(nowMs() * 0.05);
                bodyGroup.scale.setScalar(s);
            } else if (bodyGroup.scale.x !== 1) {
                bodyGroup.scale.setScalar(1);
            }
        }
    };
}
const SCREEN_W = 256;
const SCREEN_H = 128;
function applyScanlines(ctx) {
    ctx.fillStyle = 'rgba(0,0,0,0.16)';
    for(let y = 0; y < SCREEN_H; y += 4)ctx.fillRect(0, y, SCREEN_W, 1);
}
function drawScreen(ctx, kind, comp, entry) {
    ctx.fillStyle = '#08131f';
    ctx.fillRect(0, 0, SCREEN_W, SCREEN_H);
    ctx.strokeStyle = '#1d3a55';
    ctx.lineWidth = 4;
    ctx.strokeRect(2, 2, SCREEN_W - 4, SCREEN_H - 4);
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    if (kind === 'psu') {
        ctx.fillStyle = '#3d6e8f';
        ctx.font = 'bold 17px Arial, sans-serif';
        ctx.fillText('DC POWER', SCREEN_W / 2, 19);
        const v = Number(paramOf(comp.params, entry, 'voltage') ?? 5);
        ctx.fillStyle = '#6ee7f0';
        ctx.font = 'bold 52px "Courier New", monospace';
        ctx.fillText(`${v.toFixed(1)} V`, SCREEN_W / 2, 64);
        ctx.fillStyle = '#3d6e8f';
        ctx.font = 'bold 20px Arial, sans-serif';
        ctx.fillText('DC OUTPUT', SCREEN_W / 2, 106);
    } else {
        ctx.fillStyle = '#4a7a3c';
        ctx.font = 'bold 17px Arial, sans-serif';
        ctx.fillText('FUNCTION GEN', SCREEN_W / 2, 19);
        const wf = String(paramOf(comp.params, entry, 'waveform') ?? 'square');
        const fr = Number(paramOf(comp.params, entry, 'frequency') ?? 1);
        ctx.fillStyle = '#9ef07a';
        ctx.font = 'bold 40px "Courier New", monospace';
        ctx.fillText(formatHz(fr), SCREEN_W / 2, 56);
        ctx.fillStyle = '#5f9e4a';
        ctx.font = 'bold 20px Arial, sans-serif';
        ctx.fillText(wf.toUpperCase(), SCREEN_W / 2 + 40, 100);
        ctx.strokeStyle = '#9ef07a';
        ctx.lineWidth = 3;
        ctx.beginPath();
        const x0 = 34;
        const y0 = 100;
        const amp = 14;
        const period = 30;
        if (wf === 'sine') {
            for(let i = 0; i <= 60; i++){
                const x = x0 + i;
                const y = y0 - Math.sin(i / period * Math.PI * 2) * amp;
                if (i === 0) ctx.moveTo(x, y);
                else ctx.lineTo(x, y);
            }
        } else if (wf === 'triangle') {
            ctx.moveTo(x0, y0);
            ctx.lineTo(x0 + 15, y0 - amp);
            ctx.lineTo(x0 + 45, y0 + amp);
            ctx.lineTo(x0 + 60, y0);
        } else {
            ctx.moveTo(x0, y0 + amp);
            ctx.lineTo(x0, y0 - amp);
            ctx.lineTo(x0 + 30, y0 - amp);
            ctx.lineTo(x0 + 30, y0 + amp);
            ctx.lineTo(x0 + 60, y0 + amp);
            ctx.lineTo(x0 + 60, y0 - amp);
        }
        ctx.stroke();
    }
    applyScanlines(ctx);
}
function screenKey(kind, comp, entry) {
    if (kind === 'psu') return String(paramOf(comp.params, entry, 'voltage') ?? 5);
    return `${paramOf(comp.params, entry, 'waveform') ?? 'square'}|${paramOf(comp.params, entry, 'frequency') ?? 1}`;
}
let faceBrushTex;
function faceplateBrush() {
    if (faceBrushTex !== undefined) return faceBrushTex;
    faceBrushTex = null;
    if (typeof document !== 'undefined') {
        const canvas = document.createElement('canvas');
        canvas.width = 64;
        canvas.height = 256;
        const ctx = canvas.getContext('2d');
        if (ctx) {
            let seed = 0xfa11 >>> 0;
            const rnd = ()=>{
                seed = seed * 1664525 + 1013904223 >>> 0;
                return seed / 4294967296;
            };
            for(let y = 0; y < 256; y++){
                const v = 196 + Math.floor(rnd() * 59);
                ctx.fillStyle = `rgb(${v},${v},${v})`;
                ctx.fillRect(0, y, 64, 1);
            }
            const tex = new THREE.CanvasTexture(canvas);
            tex.wrapS = THREE.RepeatWrapping;
            tex.wrapT = THREE.RepeatWrapping;
            markShared(tex);
            faceBrushTex = tex;
        }
    }
    return faceBrushTex;
}
function buildInstrumentBox(comp, entry, pins, kind) {
    const group = new THREE.Group();
    const c = centroidOf(pins);
    const postZ = c.z;
    const bodyW = 6.5;
    const bodyH = 3.2;
    const bodyD = 3.2;
    const frontZ = postZ - 0.8;
    const shellGeo = cachedGeometry('inst-shell', ()=>new RoundedBoxGeometry(6.5, 3.2, 3.2, 2, 0.12));
    const shellMat = cachedMaterial('inst-shell-mat', ()=>new THREE.MeshPhysicalMaterial({
            color: 0x282c33,
            roughness: 0.55,
            metalness: 0.25
        }));
    const body = new THREE.Mesh(shellGeo, shellMat);
    body.position.set(c.x, bodyH / 2, frontZ - bodyD / 2);
    group.add(body);
    const faceplateMat = cachedMaterial('inst-faceplate', ()=>{
        const m = new THREE.MeshPhysicalMaterial({
            color: 0xc2c7cd,
            metalness: 0.8,
            roughness: 0.38
        });
        m.envMapIntensity = 1.9;
        const r = faceplateBrush();
        if (r) m.roughnessMap = r;
        return m;
    });
    const faceplate = new THREE.Mesh(cachedGeometry('inst-faceplate-geo', ()=>new THREE.BoxGeometry(6.2, 2.96, 0.08)), faceplateMat);
    faceplate.position.set(c.x, bodyH / 2, frontZ + 0.04);
    group.add(faceplate);
    const faceZ = frontZ + 0.08 + 0.02;
    const statics = [];
    const rubber = cachedMaterial('inst-rubber', ()=>new THREE.MeshPhysicalMaterial({
            color: 0x141416,
            roughness: 0.9,
            metalness: 0
        }));
    const bumperGeo = cachedGeometry('inst-bumper', ()=>new RoundedBoxGeometry(0.62, 0.62, 0.4, 1, 0.14));
    for (const sx of [
        -1,
        1
    ]){
        for (const sy of [
            0,
            1
        ]){
            for (const zPos of [
                frontZ + 0.04,
                frontZ - bodyD + 0.12
            ]){
                const b = new THREE.Mesh(bumperGeo, rubber);
                b.position.set(c.x + sx * (bodyW / 2 - 0.3), sy === 0 ? 0.31 : bodyH - 0.31, zPos);
                statics.push(b);
            }
        }
    }
    const bezelMat = cachedMaterial('inst-bezel', ()=>new THREE.MeshPhysicalMaterial({
            color: 0x101114,
            roughness: 0.6,
            metalness: 0
        }));
    const screenW = 3.6;
    const screenH = 1.6;
    const screenY = 2.05;
    const bezelD = 0.16;
    const bzTopGeo = cachedGeometry('inst-bz-top', ()=>new THREE.BoxGeometry(4.0, 0.15, bezelD));
    const bzSideGeo = cachedGeometry('inst-bz-side', ()=>new THREE.BoxGeometry(0.15, 1.6, bezelD));
    for (const sy of [
        -1,
        1
    ]){
        const rail = new THREE.Mesh(bzTopGeo, bezelMat);
        rail.position.set(c.x, screenY + sy * (1.9 / 2 + 0.07), faceZ + bezelD / 2 - 0.02);
        statics.push(rail);
    }
    for (const sx of [
        -1,
        1
    ]){
        const rail = new THREE.Mesh(bzSideGeo, bezelMat);
        rail.position.set(c.x + sx * (4.0 / 2 - 0.075), screenY, faceZ + bezelD / 2 - 0.02);
        statics.push(rail);
    }
    let redraw = null;
    if (typeof document !== 'undefined') {
        const canvas = document.createElement('canvas');
        canvas.width = SCREEN_W;
        canvas.height = SCREEN_H;
        const ctx = canvas.getContext('2d');
        if (ctx) {
            const tex = new THREE.CanvasTexture(canvas);
            tex.colorSpace = THREE.SRGBColorSpace;
            tex.anisotropy = 4;
            const screen = new THREE.Mesh(new THREE.PlaneGeometry(screenW, screenH), new THREE.MeshStandardMaterial({
                color: 0x000000,
                emissive: 0xffffff,
                emissiveMap: tex,
                emissiveIntensity: 1.0,
                roughness: 0.4,
                metalness: 0
            }));
            screen.position.set(c.x, screenY, faceZ + 0.01);
            group.add(screen);
            let lastKey = '';
            redraw = (c2, e2)=>{
                const key = screenKey(kind, c2, e2);
                if (key === lastKey) return;
                lastKey = key;
                drawScreen(ctx, kind, c2, e2);
                tex.needsUpdate = true;
            };
            redraw(comp, entry);
        }
    }
    const glassMat = cachedMaterial('inst-screen-glass', ()=>new THREE.MeshPhysicalMaterial({
            color: 0x0a0c10,
            roughness: 0.06,
            metalness: 0,
            transparent: true,
            opacity: 0.18,
            depthWrite: false
        }));
    const glass = new THREE.Mesh(cachedGeometry('inst-screen-glass-geo', ()=>new THREE.PlaneGeometry(3.7, 1.7)), glassMat);
    glass.position.set(c.x, screenY, faceZ + 0.09);
    group.add(glass);
    const model = kind === 'psu' ? 'BS-3005  DC SUPPLY' : 'BS-FG20  FUNCTION GEN';
    const modelMat = labelMaterial(model, {
        w: 256,
        h: 32,
        fg: '#2a2d31'
    });
    if (modelMat) {
        const lbl = new THREE.Mesh(cachedGeometry('inst-model-geo-sm', ()=>new THREE.PlaneGeometry(0.95, 0.12)), modelMat);
        lbl.position.set(c.x - 2.1, 0.9, faceZ);
        group.add(lbl);
    }
    const ledMat = cachedMaterial('inst-pwr-led', ()=>new THREE.MeshStandardMaterial({
            color: 0x0a2012,
            emissive: 0x35d158,
            emissiveIntensity: 1.6,
            roughness: 0.4
        }));
    const led = new THREE.Mesh(cachedGeometry('inst-pwr-led-geo', ()=>{
        const g = new THREE.CylinderGeometry(0.06, 0.06, 0.06, 12);
        g.rotateX(Math.PI / 2);
        return g;
    }), ledMat);
    led.position.set(c.x - 2.7, 0.95, faceZ + 0.02);
    group.add(led);
    const knobX = c.x + 2.45;
    const knobBase = new THREE.Mesh(cachedGeometry('inst-knob-base', ()=>{
        const g = new THREE.CylinderGeometry(0.52, 0.52, 0.08, 24);
        g.rotateX(Math.PI / 2);
        return g;
    }), bezelMat);
    knobBase.position.set(knobX, 1.0, faceZ + 0.03);
    statics.push(knobBase);
    const knob = new THREE.Mesh(cachedGeometry('inst-knob', ()=>{
        const g = new THREE.CylinderGeometry(0.44, 0.46, 0.42, 24);
        g.rotateX(Math.PI / 2);
        return g;
    }), metal(0xb9bec5, 0.3));
    knob.position.set(knobX, 1.0, faceZ + 0.27);
    group.add(knob);
    const pointer = new THREE.Mesh(cachedGeometry('inst-knob-ptr', ()=>new THREE.BoxGeometry(0.05, 0.3, 0.03)), cachedMaterial('inst-knob-ptr-mat', ()=>new THREE.MeshPhysicalMaterial({
            color: 0xe8eaee,
            roughness: 0.4,
            metalness: 0
        })));
    pointer.position.set(knobX, 1.22, faceZ + 0.485);
    group.add(pointer);
    const knobLbl = labelMaterial(kind === 'psu' ? 'VOLTAGE' : 'FREQUENCY', {
        w: 128,
        h: 32,
        fg: '#2a2d31'
    });
    if (knobLbl) {
        const lbl = new THREE.Mesh(cachedGeometry('inst-knob-lbl-geo', ()=>new THREE.PlaneGeometry(0.9, 0.22)), knobLbl);
        lbl.position.set(knobX, 0.32, faceZ);
        group.add(lbl);
    }
    const plateFront = frontZ + 0.08;
    const studR = 0.1;
    const axisY = TERMINAL_TOP_Y - studR;
    const hexGeo = cachedGeometry('inst-post-hex-z', ()=>{
        const g = new THREE.CylinderGeometry(0.32, 0.32, 0.2, 6);
        g.rotateX(Math.PI / 2);
        return g;
    });
    const barrelGeo = cachedGeometry('inst-post-barrel-z', ()=>{
        const g = new THREE.CylinderGeometry(0.21, 0.21, 0.48, 18);
        g.rotateX(Math.PI / 2);
        return g;
    });
    const grooveGeo = cachedGeometry('inst-post-groove', ()=>new THREE.TorusGeometry(0.21, 0.022, 6, 18));
    const studGeo = cachedGeometry('inst-post-stud-z', ()=>{
        const g = new THREE.CylinderGeometry(0.1, 0.1, 0.29, 14);
        g.rotateX(Math.PI / 2);
        return g;
    });
    const crossGeo = cachedGeometry('inst-post-cross-v', ()=>new THREE.CylinderGeometry(0.045, 0.045, 0.26, 8));
    const domeGeo = cachedGeometry('inst-post-dome-z', ()=>{
        const g = new THREE.CylinderGeometry(0.13, 0.16, 0.12, 14);
        g.rotateX(Math.PI / 2);
        return g;
    });
    const darkMat = cachedMaterial('inst-post-dark', ()=>new THREE.MeshPhysicalMaterial({
            color: 0x0c0c0e,
            roughness: 0.8,
            metalness: 0
        }));
    const postLabels = kind === 'psu' ? [
        '+',
        '−'
    ] : [
        'OUT',
        'GND'
    ];
    pins.forEach((p, i)=>{
        const insulator = plastic(i === 0 ? 0xc02020 : 0x1a1a1d, 0.32);
        const hex = new THREE.Mesh(hexGeo, metal(0xc9ccd1, 0.28));
        hex.position.set(p.x, axisY, plateFront + 0.06);
        statics.push(hex);
        const barrel = new THREE.Mesh(barrelGeo, insulator);
        barrel.position.set(p.x, axisY, plateFront + 0.38);
        statics.push(barrel);
        for (const gz of [
            0.3,
            0.48
        ]){
            const groove = new THREE.Mesh(grooveGeo, insulator);
            groove.position.set(p.x, axisY, plateFront + gz);
            statics.push(groove);
        }
        const stud = new THREE.Mesh(studGeo, metal(0xd8dadd, 0.25));
        stud.position.set(p.x, axisY, p.z - 0.025);
        statics.push(stud);
        const cross = new THREE.Mesh(crossGeo, darkMat);
        cross.position.set(p.x, axisY, p.z);
        statics.push(cross);
        const dome = new THREE.Mesh(domeGeo, metal(0xd8dadd, 0.25));
        dome.position.set(p.x, axisY, p.z + 0.16);
        statics.push(dome);
        const lblMat = labelMaterial(postLabels[i] ?? '', {
            w: 128,
            h: 64,
            fg: i === 0 ? '#8c1f1f' : '#2b2e33'
        });
        if (lblMat && postLabels[i]) {
            const lbl = new THREE.Mesh(new THREE.PlaneGeometry(0.8, 0.36), lblMat);
            lbl.position.set(p.x + (i === 0 ? 0.78 : -0.78), axisY, faceZ);
            group.add(lbl);
        }
    });
    for (const m of mergeStatic(statics))group.add(m);
    const pinWorld = pins.map((p)=>new THREE.Vector3(p.x, TERMINAL_TOP_Y, p.z));
    return {
        object: group,
        pinWorld,
        update: (c2, e2)=>{
            redraw?.(c2, e2);
        }
    };
}
const CHANNEL_COLORS = {
    1: 0xf2c41d,
    2: 0x18c5c5,
    3: 0xd024d0,
    4: 0x27b53c
};
function buildProbe(comp, entry, pins) {
    const group = new THREE.Group();
    const p = pins[0] ?? new THREE.Vector3();
    const ch = Math.round(Number(paramOf(comp.params, entry, 'channel') ?? 1));
    const color = CHANNEL_COLORS[ch] ?? CHANNEL_COLORS[1];
    const statics = [];
    statics.push(legMesh([
        new THREE.Vector3(p.x, HOLE_DEPTH + 0.04, p.z),
        new THREE.Vector3(p.x, 0.22, p.z),
        new THREE.Vector3(p.x, 0.36, p.z + 0.14),
        new THREE.Vector3(p.x, 0.47, p.z + 0.07),
        new THREE.Vector3(p.x, 0.52, p.z - 0.05),
        new THREE.Vector3(p.x, 0.62, p.z - 0.14)
    ], 0.04, metal(0xd8dadd, 0.25)));
    const lean = new THREE.Group();
    lean.position.set(p.x, 0.42, p.z);
    lean.rotation.x = -0.7;
    const boot = plastic(0x26262a, 0.5);
    const noseGeo = cachedGeometry('probe-nose', ()=>new THREE.CylinderGeometry(0.17, 0.06, 0.5, 14));
    const nose = new THREE.Mesh(noseGeo, boot);
    nose.position.y = 0.35;
    lean.add(nose);
    const collarGeo = cachedGeometry('probe-collar', ()=>new THREE.CylinderGeometry(0.24, 0.19, 0.2, 14));
    const collar = new THREE.Mesh(collarGeo, boot);
    collar.position.y = 0.7;
    lean.add(collar);
    const bodyGeo = cachedGeometry('probe-body', ()=>new THREE.CylinderGeometry(0.24, 0.24, 1.0, 14));
    const bodyMesh = new THREE.Mesh(bodyGeo, boot);
    bodyMesh.position.y = 1.3;
    lean.add(bodyMesh);
    const ribGeo = cachedGeometry('probe-rib', ()=>new THREE.TorusGeometry(0.245, 0.022, 6, 14));
    for (const ry of [
        1.0,
        1.14,
        1.28
    ]){
        const rib = new THREE.Mesh(ribGeo, boot);
        rib.rotation.x = Math.PI / 2;
        rib.position.y = ry;
        lean.add(rib);
    }
    const ringGeo = cachedGeometry('probe-ring', ()=>new THREE.CylinderGeometry(0.25, 0.25, 0.16, 14));
    const ring = new THREE.Mesh(ringGeo, plastic(color, 0.4));
    ring.position.y = 1.62;
    lean.add(ring);
    const tailGeo = cachedGeometry('probe-tail', ()=>new THREE.CylinderGeometry(0.1, 0.17, 0.6, 12));
    const tail = new THREE.Mesh(tailGeo, boot);
    tail.position.y = 2.05;
    lean.add(tail);
    const tipGeo = cachedGeometry('probe-tip-ball', ()=>new THREE.SphereGeometry(0.1, 10, 8));
    const ball = new THREE.Mesh(tipGeo, boot);
    ball.position.y = 2.36;
    lean.add(ball);
    statics.push(lean);
    for (const m of mergeStatic(statics))group.add(m);
    return {
        object: group,
        pinWorld: pins.map((q)=>q.clone())
    };
}

return {buildBuzzer,buildInstrumentBox,buildProbe}})();
const $29=(()=>{
const {BuildResult,VisualUpdater,centroidOf,frameBetween,markShared}=$18;
const registry = new Map();
const loads = new Map();
function registerModelOverride(type, url) {
    if (registry.get(type) !== url) loads.delete(type);
    registry.set(type, url);
}
function hasModelOverride(type) {
    return registry.has(type);
}
function clearModelOverrides() {
    registry.clear();
    loads.clear();
}
function loadModelOverride(type) {
    const url = registry.get(type);
    if (!url) return Promise.resolve(null);
    let p = loads.get(type);
    if (!p) {
        p = loadGltfScene(url).catch(()=>null);
        loads.set(type, p);
    }
    return p;
}
async function loadGltfScene(url) {
    const { GLTFLoader } = await Promise.reject();
    const gltf = await new GLTFLoader().loadAsync(url);
    const scene = gltf.scene;
    scene.traverse((o)=>{
        const any = o;
        if (any.geometry) markShared(any.geometry);
        const mats = Array.isArray(any.material) ? any.material : any.material ? [
            any.material
        ] : [];
        for (const m of mats){
            markShared(m);
            for (const value of Object.values(m)){
                if (value && value.isTexture) markShared(value);
            }
        }
    });
    return scene;
}
function tryModelOverride(_comp, entry, pins, buildProcedural) {
    if (!registry.has(entry.type)) return null;
    const root = new THREE.Group();
    let inner = null;
    const c = centroidOf(pins);
    const first = pins[0] ?? new THREE.Vector3();
    const last = pins[pins.length - 1] ?? first;
    const angleY = pins.length >= 2 ? frameBetween(first, last).angleY : 0;
    void loadModelOverride(entry.type).then((scene)=>{
        if (scene) {
            const inst = scene.clone(true);
            inst.position.set(c.x, 0, c.z);
            inst.rotation.y = angleY;
            root.add(inst);
        } else {
            try {
                const res = buildProcedural();
                root.add(res.object);
                inner = res.update ?? null;
            } catch  {}
        }
    });
    return {
        object: root,
        pinWorld: pins.map((p)=>p.clone()),
        update: (c2, e2, t)=>{
            inner?.(c2, e2, t);
        }
    };
}

return {registerModelOverride,hasModelOverride,clearModelOverrides,loadModelOverride,tryModelOverride}})();
const $20=(()=>{
const {BuildResult,VisualUpdater,centroidOf,isSharedResource,plastic,topLabel}=$18;
const {buildCapacitor,buildDiode,buildInductor,buildPhotoresistor,buildPotentiometer,buildResistor}=$21;
const {buildLed,buildTo92}=$22;
const {buildButton,buildDipSwitch,buildSlideSwitch}=$23;
const {buildDip,buildSevenSeg}=$25;
const {buildBuzzer,buildInstrumentBox,buildProbe}=$26;
const {tryModelOverride}=$29;
const updaters = new WeakMap();
function buildComponentObject(comp, entry, pinPositions, routed) {
    const result = tryModelOverride(comp, entry, pinPositions, ()=>dispatch(comp, entry, pinPositions, routed)) ?? dispatch(comp, entry, pinPositions, routed);
    if (result.update) updaters.set(result.object, result.update);
    return {
        object: result.object,
        pinWorld: result.pinWorld
    };
}
function updateComponentVisual(built, comp, entry, telemetry) {
    updaters.get(built.object)?.(comp, entry, telemetry);
}
const TEXTURE_SLOTS = [
    'map',
    'normalMap',
    'roughnessMap',
    'metalnessMap',
    'emissiveMap',
    'aoMap',
    'alphaMap',
    'bumpMap',
    'lightMap'
];
function disposeComponentObject(root) {
    const geos = new Set();
    const mats = new Set();
    root.traverse((o)=>{
        const any = o;
        const geo = any.geometry;
        if (geo && typeof geo.dispose === 'function' && !isSharedResource(geo)) geos.add(geo);
        const mat = any.material;
        if (Array.isArray(mat)) {
            for (const m of mat){
                if (m && m.isMaterial && !isSharedResource(m)) mats.add(m);
            }
        } else if (mat && mat.isMaterial && !isSharedResource(mat)) {
            mats.add(mat);
        }
    });
    for (const geo of geos)geo.dispose();
    for (const mat of mats){
        const anyMat = mat;
        for (const slot of TEXTURE_SLOTS){
            const tex = anyMat[slot];
            if (tex && tex.isTexture && !isSharedResource(tex)) tex.dispose();
        }
        mat.dispose();
    }
}
function dispatch(comp, entry, pins, routed) {
    const shape = entry.visual?.shape;
    try {
        switch(shape){
            case 'resistor':
                if (pins.length >= 2) return buildResistor(comp, entry, pins, routed);
                break;
            case 'capacitor':
                if (pins.length >= 2) return buildCapacitor(comp, entry, pins, routed);
                break;
            case 'inductor':
                if (pins.length >= 2) return buildInductor(comp, entry, pins, routed);
                break;
            case 'pot':
            case 'potentiometer':
                if (pins.length >= 3) return buildPotentiometer(comp, entry, pins);
                break;
            case 'ldr':
            case 'photoresistor':
                if (pins.length >= 2) return buildPhotoresistor(comp, entry, pins, routed);
                break;
            case 'diode':
                if (pins.length >= 2) return buildDiode(comp, entry, pins, routed);
                break;
            case 'led':
                if (pins.length >= 2) return buildLed(comp, entry, pins, routed);
                break;
            case 'to92':
                if (pins.length >= 2) return buildTo92(comp, entry, pins, routed);
                break;
            case 'button':
                if (pins.length >= 1) return buildButton(comp, entry, pins);
                break;
            case 'slide':
                if (pins.length >= 2) return buildSlideSwitch(comp, entry, pins);
                break;
            case 'dipswitch':
                if (pins.length >= 2) return buildDipSwitch(comp, entry, pins);
                break;
            case 'dip':
                if (pins.length >= 2) return buildDip(comp, entry, pins);
                break;
            case 'sevenseg':
                if (pins.length >= 2) return buildSevenSeg(comp, entry, pins);
                break;
            case 'buzzer':
                if (pins.length >= 1) return buildBuzzer(comp, entry, pins);
                break;
            case 'psu':
                if (pins.length >= 1) return buildInstrumentBox(comp, entry, pins, 'psu');
                break;
            case 'fungen':
                if (pins.length >= 1) return buildInstrumentBox(comp, entry, pins, 'fungen');
                break;
            case 'probe':
                if (pins.length >= 1) return buildProbe(comp, entry, pins);
                break;
        }
    } catch  {}
    return buildFallback(comp, entry, pins);
}
function buildFallback(_comp, entry, pins) {
    const center = centroidOf(pins);
    const w = Math.max(1.5, pins.length);
    const mesh = new THREE.Mesh(new THREE.BoxGeometry(w, 1.2, 1.2), plastic(0x6688aa, 0.6));
    mesh.position.set(center.x, 0.9, center.z);
    const group = new THREE.Group();
    group.add(mesh);
    const lblW = Math.min(w - 0.2, 3.2);
    const lbl = topLabel(entry.label.split(/\s+/)[0] ?? entry.type, lblW, lblW / 3.2, {
        w: 256,
        h: 80,
        fg: '#e6e6e6'
    });
    if (lbl) {
        lbl.position.set(center.x, 1.52, center.z);
        group.add(lbl);
    }
    return {
        object: group,
        pinWorld: pins.map((p)=>p.clone())
    };
}

return {buildComponentObject,updateComponentVisual,disposeComponentObject}})();
export const {SimEngine}=$0;
export const {getEntry}=$1;
export const {boardConfigOf}=$12;
export const {componentPinHoles,holePosition,parseHole,offboardTerminalPosition,boardExtents}=$13;
export const {buildBoard}=$17;
export const {buildComponentObject,updateComponentVisual}=$20;
export const {planRoutes,wireGeometry,routedComponentPose,wireColorFor,TERMINAL_TOP_Y}=$27;
